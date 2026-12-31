/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerRelabel
public import ATSP.Runtime.EulerRelax

/-!
# Polynomial time for shortest directed support walks

The table retains only vertex names. Its length is bounded by the supplied
order even when that order has repetitions. The charge used in comparisons
is recomputed from the input rationals for each retained walk.
-/

set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.EulerPaths
open Network Paths Machine

variable {Ω : Type*} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {X C : Ω → Matrix A} {L D : Ω → List A} {s t : Ω → A} {k : Ω → ℕ}

private def room (l b k : ℕ) := l*(2*(2*b+1+k*(2*b+1))+1)

private theorem room_time (hl : Runs e L) (hk : Runs e k) :
    Runs e (fun x => room (L x).length (bits (L x)) (k x)) := by
  have two : Runs e (fun _ => 2 : Ω → ℕ) := .const _
  have one : Runs e (fun _ => 1 : Ω → ℕ) := .const _
  have v := (two.times hl.length).plus one
  exact hl.count.times ((two.times (v.plus (hk.times v))).plus one)

variable [DecidableEq A]

private theorem room_bound {x : Amount A} {c : A → A → ℚ} {S : Finset A} {v : A}
    {l : List A} {i n : ℕ} (hi : i ≤ n) :
    bits (table x S v c l i) ≤ room l.length (bits l) n := by
  refine bits_list table_size ?_
  rintro ⟨a,b⟩ h
  have sub := contained h
  have len : b.length ≤ n := (sound h).2.le.trans hi
  rw [bits_pair]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (bits_mem sub.1)) 1)
    (bits_list len (fun _ hh => bits_mem (sub.2 hh)))

theorem table_time (hx : Runs e X) (hd : Runs e D) (ht : Runs e t) (hc : Runs e C)
    (hl : Runs e L) (hk : Runs e k) :
    Runs e (fun x => table (value (X x)) (D x).toFinset (t x) (fee (C x)) (L x) (k x)) := by
  let states := fun x => table (value (X x)) (D x).toFinset (t x) (fee (C x)) (L x)
  exact hk.iter states (.const []) (extend_time hx.outer hd.outer ht.outer hc.outer hl.outer .prev)
    (room_time hl hk).bound (fun _ _ hi => room_bound hi)

theorem search_time (hl : Runs e L) (hx : Runs e X) (hd : Runs e D) (hc : Runs e C)
    (hs : Runs e s) (ht : Runs e t) (hk : Runs e k) :
    Runs e (fun x => search (L x) (X x) (D x) (C x) (s x) (t x) (k x)) :=
  best_time hc hs (row_time hs (table_time hx hd ht hc hl hk))

variable {V : Ω → Type} [∀ x, DecidableEq (V x)] [∀ x, Fintype (V x)]
    {f : ∀ x, V x ↪ A} {xs : ∀ x, List (V x)} {x : ∀ y, Amount (V y)}
    {reg : ∀ y, Finset (V y)} {c : ∀ y, V y → V y → ℚ} {u v : ∀ y, V y}

theorem shortest_time (ho : Scan e xs (fun y => f y)) (hx : Runs e X)
    (hd : Runs e D) (hc : Runs e C) (hu : Runs e (fun y => f y (u y)))
    (hv : Runs e (fun y => f y (v y))) (hn : Runs e (fun y => Fintype.card (V y)))
    (ax : ∀ y i j, value (X y) (f y i,f y j) = x y (i,j))
    (ar : ∀ y i, f y i ∈ D y ↔ i ∈ reg y)
    (ac : ∀ y i j, fee (C y) (f y i) (f y j) = c y i j) :
    Runs e (fun y => (shortest (xs y) (x y) (reg y) (c y) (u y) (v y)).map
      (List.map (f y))) :=
  (search_time ho hx hd hc hu hv hn).congr fun y =>
    search_eq (ax y) (ar y) (ac y) _ _ _

end ATSP.Runtime.EulerPaths
