/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Owner
public import ATSP.Runtime.BlockTime

/-! # The next block and its owner, including the first unvisited vertex -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
namespace ATSP.Runtime.Reach
open ATSP.Machine Pricing Finset
attribute [local instance 5000] Finset.decidableDforallFinset

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {a : ∀ x, Amount (Fin (n x))} {s : ∀ x, Fin (n x)}
    {S T W : ∀ x, Finset (Fin (n x))} {A : ∀ x, Finset (Finset (Fin (n x)))}
    {L : ∀ x, List (Fin (n x))}

theorem opened_time (hn : Runs e n) (ha : HasFamily e A) (hs : HasVertices e S) :
    HasFamily e (fun x => opened (A x) (S x)) := by
  refine HasSet.insert (i := fun _ => univ)
    (ha.filter (fun x U => ¬Disjoint U (S x)) ?_) (vertices hn)
  exact (disjoint_time (e := setRead A e (fun x => pack (vertex (n x))))
    (D := fun v => v.item) (S := fun v => S v.w) HasSet.item hs.capture).compl

theorem covers_time (ha : HasFamily e A) (ht : HasVertices e T)
    (hi : Runs e (fun x => (s x).val)) :
    Runs e (fun x => decide (∀ R ∈ A x, T x ⊆ R → s x ∈ R)) := by
  refine ha.forallMem (fun x R => T x ⊆ R → s x ∈ R) ?_
  have h : HasVertices (setRead A e (fun x => pack (vertex (n x)))) (fun u => u.item) :=
    HasSet.item
  have t : HasVertices (setRead A e (fun x => pack (vertex (n x)))) (fun u => T u.w) := ht.capture
  exact (t.subset h).imp (h.mem (i := fun v => s v.w) hi.capture)

theorem region_time (hn : Runs e n) (ha : HasFamily e A) (hs : HasVertices e S)
    (ht : HasVertices e T) :
    HasVertices e (fun x => region (A x) (S x) (T x)) := by
  refine (vertices hn).filter (fun x i => ∀ R ∈ opened (A x) (S x), T x ⊆ R → i ∈ R) ?_
  exact covers_time (e := setRead (fun x => (univ : Finset (Fin (n x)))) e (fun x => vertex (n x)))
    (A := fun v => opened (A v.w) (S v.w)) (T := fun v => T v.w) (s := fun v => v.item)
    (opened_time hn ha hs).capture ht.capture HasSet.item

abbrev HasOrder (e : Ω → R) {n : Ω → ℕ} (L : ∀ x, List (Fin (n x))) :=
  Scan e L (fun x => vertex (n x))

theorem first_time (hl : HasOrder e L) (hs : HasVertices e S)
    (he : ∀ x, (L x).find? (fun v => decide (v ∉ S x)) = some (s x)) :
    Runs e (fun x => (s x).val) := by
  have hh : Scan e (fun x => (L x).filter (fun v => decide (v ∉ S x)))
      (fun x => vertex (n x)) := by
    refine hl.filter (fun x v => decide (v ∉ S x)) ?_
    have t : HasVertices (ATSP.Machine.read L e (fun x => vertex (n x))) (fun u => S u.w) := hs.capture
    exact (t.mem (i := fun u => u.item) (Runs.item _ _ _)).compl
  apply (Runs.headD hh (.const 0)).congr
  intro x
  have h := he x
  rw [← List.head?_filter] at h
  dsimp only
  generalize (L x).filter (fun v => decide (v ∉ S x)) = l at h ⊢
  cases l with
  | nil => contradiction
  | cons y l =>
    have hy : y = s x := Option.some.inj h
    subst y
    rfl

theorem locate_time (hx : HasGraph e a) (ha : HasFamily e A) (hs : HasVertices e S)
    (hl : HasOrder e L) (he : ∀ x, locate (L x) (a x) (A x) (S x) = some (T x,W x)) :
    HasVertices e T ∧ HasVertices e W := by
  have h (x : Ω) : ∃ i, (L x).find? (fun v => decide (v ∉ S x)) = some i ∧
      block (a x) (A x) (S x) i = T x ∧ region (A x) (S x) (T x) = W x := by
    have hu := he x
    unfold locate at hu
    cases h₁ : (L x).find? (fun v => decide (v ∉ S x)) with
    | none => rw [h₁] at hu; contradiction
    | some i =>
      rw [h₁,Option.map_some] at hu
      obtain ⟨hb,hr⟩ := Prod.mk.inj (Option.some.inj hu)
      exact ⟨i,rfl,hb,hb ▸ hr⟩
  choose i fi bi ri using h
  have ht : HasVertices e T := (block_time hx ha hs (first_time hl hs fi)).congr fun x =>
    congrArg (pack (vertex (n x))) (bi x)
  exact ⟨ht,(region_time hx.fst ha hs ht).congr fun x => congrArg (pack (vertex (n x))) (ri x)⟩

end ATSP.Runtime.Reach
