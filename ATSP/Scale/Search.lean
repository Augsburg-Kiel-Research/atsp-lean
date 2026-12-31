/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scale.Average
import Mathlib.Data.Finset.Sort

/-!
# Deterministic search over the rational endpoints

Only comparisons of rational costs are used here. Both orientations are
tested, even for the left limit at a threshold shared by several nodes.
Any rational cost function dominated by the corresponding affine bounds
can be used, including the cost after a further cost-reducing operation.
-/

@[expose] public section
namespace ATSP.Scale

open ATSP.Certificate.Tour.Scales Finset

abbrev Score := Test → Bool → ℚ

/-- All candidates following the initial test at scale two. -/
def candidates (T : Finset ℚ) : List Test :=
  let L := (interior T).sort (· ≤ ·)
  (3,false) :: (L.map (fun r => (r,false)) ++ L.map (fun r => (r,true)))

theorem mem_candidates (T : Finset ℚ) (p : Test) :
    p = (2,false) ∨ p ∈ candidates T ↔ p ∈ tests T := by
  simp only [candidates,tests,List.mem_cons,List.mem_append,List.mem_map,mem_sort,
    mem_union,mem_insert,mem_singleton,mem_image,or_assoc]

theorem candidates_length (T : Finset ℚ) :
    1 + (candidates T).length ≤ 2 + 2*T.card := by
  simp only [candidates,List.length_cons,List.length_append,List.length_map,length_sort]
  have h : (interior T).card ≤ T.card := card_filter_le _ _
  omega

def scan (c : Test → ℚ) : List Test → Test
  | [] => (2,false)
  | p :: ps =>
    let q := scan c ps
    if c p < c q then p else q

private theorem scan_spec (c : Test → ℚ) (L : List Test) :
    (scan c L = (2,false) ∨ scan c L ∈ L) ∧
    ∀ q, q = (2,false) ∨ q ∈ L → c (scan c L) ≤ c q := by
  induction L with
  | nil =>
    simp [scan]
  | cons p ps ih =>
    rw [scan]
    simp only [List.mem_cons]
    split
    · rename_i h
      refine ⟨.inr (.inl rfl),?_⟩
      rintro q (hq|he|hm)
      · exact h.le.trans (ih.2 q (.inl hq))
      · exact le_of_eq (congrArg c he.symm)
      · exact h.le.trans (ih.2 q (.inr hm))
    · rename_i h
      refine ⟨ih.1.imp_right (.inr ·),?_⟩
      rintro q (hq|he|hm)
      · exact ih.2 q (.inl hq)
      · exact (le_of_not_gt h).trans_eq (congrArg c he.symm)
      · exact ih.2 q (.inr hm)

def search (T : Finset ℚ) (cost : Score) : Test × Bool :=
  let p := scan (fun t => min (cost t false) (cost t true)) (candidates T)
  (p, decide (cost p true < cost p false))

theorem search_spec (T : Finset ℚ) (cost : Score) :
    (search T cost).1 ∈ tests T ∧
    ∀ q ∈ tests T, ∀ o, cost (search T cost).1 (search T cost).2 ≤ cost q o := by
  let c (t : Test) := min (cost t false) (cost t true)
  let p := scan c (candidates T)
  have h := scan_spec c (candidates T)
  refine ⟨(mem_candidates T p).mp h.1,fun q hq o => ?_⟩
  have eq : cost (search T cost).1 (search T cost).2 = c p := by
    change cost p (decide (cost p true < cost p false)) = min _ _
    by_cases hlt : cost p true < cost p false
    · rw [decide_eq_true hlt,min_eq_right hlt.le]
    · rw [decide_eq_false hlt,min_eq_left (le_of_not_gt hlt)]
  rw [eq]
  apply (h.2 q ((mem_candidates T q).mpr hq)).trans
  cases o
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- The selected test meets the global factor under the local expected
charge bounds. Only the proof uses the distribution. -/
theorem search_certified {ι : Type*} (T : Finset ℚ) (S : Finset ι) (cost : Score)
    (f : Lines) (P : ℝ) (hp : 0 ≤ P)
    (comparison : ∀ q ∈ tests T, ∀ o, (cost q o : ℝ) ≤ trial f T q o)
    (cover : ∀ D : Distribution (cuts T) rows, ∃ (gate : ι → Charge) (A : ι → ℝ),
      (∑ i ∈ S, A i ≤ P) ∧
      (∀ i ∈ S, expectation D.law (gate i) ≤ (allowance + 4*eps) * A i) ∧
      ∀ s, 2 ≤ s → s < 3 → ∀ o, value f T s o ≤ s*P + ∑ i ∈ S, gate i s o) :
    (search T cost).1 ∈ tests T ∧
    (cost (search T cost).1 (search T cost).2 : ℝ) ≤ 5664071/1000000 * P := by
  obtain ⟨q,hq,o,h⟩ := certified_endpoint T S f P hp cover
  obtain ⟨mem,le⟩ := search_spec T cost
  exact ⟨mem, (Rat.cast_le.mpr (le q hq o)).trans ((comparison q hq o).trans h)⟩

end ATSP.Scale
