/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OfferSolve
public import ATSP.Runtime.SplitTime

/-! # Machine operations on the enumerations used by local offer LPs -/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000
@[expose] public section
namespace ATSP.Runtime.GateTape
open ATSP.Machine BoxLP

abbrev items (I : Type) [o : Order I] := o.items

def table {I A : Type} [Order I] (a : I → A) (f : I → ℚ) :=
  (items I).map fun i => (a i,f i)

theorem read_table {I A : Type} [o : Order I] [BEq A] [LawfulBEq A] (a : I → A)
    (ha : Function.Injective a) (f : I → ℚ) (i : I) :
    (table a f).lookup (a i) = some (f i) := by
  suffices hh : ∀ l : List I, i ∈ l → (l.map (fun j => (a j,f j))).lookup (a i) = some (f i)
    from hh o.items (o.full i)
  intro l hi
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    by_cases h : i = j
    · subst j; simp
    · simp [List.lookup_cons,show (a i == a j) = false from by simpa using ha.ne h,ih ((List.mem_cons.mp hi).resolve_left h)]

variable {Ω : Type*} {R A B : Type} [Code R] [Code A] [Code B] {e : Ω → R}
    {I J : Ω → Type} {a : ∀ x, I x → A} {b : ∀ x, J x → B}
    [∀ x, Order (I x)] [∀ x, Order (J x)]

abbrev Catalog (e : Ω → R) {I : Ω → Type} [∀ x, Order (I x)] (a : ∀ x, I x → A) :=
  Scan e (fun x => items (I x)) a

theorem product (h : Catalog e a) (k : Catalog e b) :
    Catalog e (I := fun x => I x × J x) (fun x => Prod.map (a x) (b x)) := by
  apply h.bind (fun x i => (items (J x)).map fun j => (i,j))
  have g : Scan (read (fun x => items (I x)) e a) (fun u => items (J u.w))
      (fun u => b u.w) := Runs.capture k
  exact g.mapTo (fun u j => (u.item,j)) _ ((Runs.item _ _ _).capture.pair (Runs.item _ _ _))

theorem both {C : Type} [Code C] {f : ∀ x, I x ⊕ J x → C}
    (h : Catalog e (fun x i => f x (.inl i))) (k : Catalog e (fun x j => f x (.inr j))) :
    Catalog e f :=
  (Runs.append h k).congr fun x => by
    change _ = (((items (I x)).map Sum.inl ++ (items (J x)).map Sum.inr).map (f x))
    rw [List.map_append,List.map_map,List.map_map]
    rfl

theorem lookup [BEq A] [LawfulBEq A] {f : ∀ x, I x → ℚ} {i : ∀ x, I x}
    (ha : ∀ x, Function.Injective (a x)) (h : Runs e (fun x => table (a x) (f x)))
    (k : Runs e (fun x => a x (i x))) :
    Runs e (fun x => f x (i x)) :=
  ((h.lookup k).getD (.const 0)).congr fun x => by rw [read_table _ (ha x)]; rfl

end ATSP.Runtime.GateTape
