/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.LevelPrices

/-! # Exact edge costs from a sparse ledger -/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000
@[expose] public section
namespace ATSP.Runtime.Pricing
open ATSP.Machine Prices Prices.Compact ATSP.Path Finset

abbrev Ledger := List (List ℕ × ℚ)

def entersList (s : List ℕ) (i j : ℕ) : ℚ := if j ∈ s ∧ i ∉ s then 1 else 0

def tollAt (l : Ledger) (i j : ℕ) : ℚ :=
  (l.map fun r => r.2 * (entersList r.1 i j + entersList r.1 j i) / 2).sum

theorem enter_eq {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) :
    entersList (pack (vertex n) S) i.val j.val = enters S (i,j) := by
  change entersList (pack (vertex n) S) (vertex n i) (vertex n j) = _
  simp [entersList,enters]

theorem tollAt_eq {n : ℕ} (p : Point (Fin n)) (B : Finset (Fin n)) (i j : Fin n) :
    tollAt (ledger p B) i.val j.val = toll (prices p B) i j := by
  rw [← Sparse.edge_eq,tollAt,ledger,List.map_map,← List.sum_toFinset _
    (ordered_nodup _ _),ordered_set,Sparse.edge,Sparse.shores,Finset.sum_image]
  · simp only [Function.comp_def,enter_eq]
    exact (Finset.sum_attach (Sparse.valid p B)
      (fun S => rate p S * (enters S (i,j) + enters S (j,i)) / 2)).symm
  · intro a _ b _ he
    exact Subtype.ext (congrArg (fun S : Shore B => S.val) he)

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R}
    {l : Ω → Ledger} {i j : Ω → ℕ}

theorem enters_time {S : Ω → List ℕ} (hs : Runs e S) (hi : Runs e i) (hj : Runs e j) :
    Runs e (fun x => entersList (S x) (i x) (j x)) :=
  ((hs.member hj).conj (hs.member hi).compl).branch (.const 1) (.const 0)

theorem toll_time (hl : Runs e l) (hi : Runs e i) (hj : Runs e j) :
    Runs e (fun x => tollAt (l x) (i x) (j x)) := by
  have r := Runs.slot (u := l) (e := e)
  refine (hl.select (fun x r => r.2 *
    (entersList r.1 (i x) (j x) + entersList r.1 (j x) (i x)) / 2) ?_).sum
  exact (r.snd.mul ((enters_time r.fst hi.capture hj.capture).add
    (enters_time r.fst hj.capture hi.capture))).div (.const 2)

end ATSP.Runtime.Pricing
