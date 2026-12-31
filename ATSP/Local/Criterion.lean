/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Trials
public import ATSP.Certificate.Tour.LocalPort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

/-! # The polynomial candidate bound and reduction to the certificate

The table has one route per pair. For each pivot and direction there are
at most (n² + 2)² pairs and (n² + 2)n additional routes. Failed tests
yield all forward and reverse pivot rows at the same minimizing pair.
-/

@[expose] public section
namespace ATSP.Local
open Finset ATSP.Path Scale.Ports Certificate.Tour Rank

variable {V I O : Type*} [DecidableEq V] [Fintype V] [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] {T : Finset V} {x : Amount V}
    {A : Finset (Finset V)} {Y : A → ℚ} {U : T → T → ℚ}
    {s : Scales.Row} {L : Table.Labels I T s} {R : Table.Labels O T s} {G : Table.Geometry T}

structure Instance (x : Amount V) (T : Finset V) (Y : A → ℚ) (d : T → T → ℚ) : Prop where
  tour : TourFeasible x
  proper : T ≠ univ
  shores : Shores x T A
  inhabited : ∀ R ∈ A, R.Nonempty
  tight : ∀ R ∈ A, incoming x R = 1
  nonneg : ∀ R, 0 ≤ Y R
  strong : Prices.Strong x T
  length : Lengths x T Y d

def count (n m : ℕ) := (n*n + 2)*(n*n + 2) + (n*n + 2)*m

def budget (n m : ℕ) := m*m + m*(count n m + count n m)

variable (input : Labels x T L.loc L.total) (output : Labels (rev x) T R.loc R.total)
    (M : Table.Model L R G)

private theorem count_le {P Q : Bundle V} {v : V}
    (l : Valid x T v A P) (r : Valid (rev x) T v A Q) :
    (P.n+1)*(Q.n+1)+(Q.n+1)*T.card ≤ count (Fintype.card V) T.card := by
  have hp := Nat.add_le_add_right l.size 1
  have hq := Nat.add_le_add_right r.size 1
  exact Nat.add_le_add (Nat.mul_le_mul hp hq) (Nat.mul_le_mul_right _ hq)

include input output

theorem two_directions (h : Instance x T Y G.length) (i j v : T) (ξ : ℚ) :
    let b := count (Fintype.card V) T.card
    Trials x T Y ξ (b+b) (∀ r, Table.PivotValid ((M.value i j v).arms s ξ r)) := by
  intro b
  obtain ⟨P,Q,hp,hq,pair⟩ := lemma_six h.tour h.proper v.property h.shores h.tight
  obtain ⟨l,pl⟩ := side h.shores h.strong h.length hp input
    (M.input_bound i j v) (M.input_far i j v) (M.input_marginals i j v)
  obtain ⟨r,pr⟩ := side h.shores.reversed (reversed_strong h.strong) h.length.reverse hq output
    (M.output_bound i j v) (M.output_far i j v) (M.output_marginals i j v)
  have hh := pivot_trials (d := (M.value i j v).arms s ξ false) l r h.shores h.inhabited h.nonneg
    h.strong pair pl
  have swap (U) (hr : U ∈ A) (hn : v.val ∉ U) : Q.visit U + P.visit U ≤ 1 :=
    (add_comm _ _).le.trans (pair _ hr hn)
  have rr := pivot_trials (d := (M.value i j v).arms s ξ true) r l h.shores.reversed
    h.inhabited h.nonneg (reversed_strong h.strong) swap pr
  have h1 := hh.weaken (count_le hp hq)
  have h2 := (Trials.reversed (x := x) rr).weaken (count_le hq hp)
  exact (h1.combine h2).imp fun ⟨a,b⟩ => Bool.rec a b

/-- The failed table determines ξ. The pivot list then supplies all
`PivotValid` conclusions in the graph-to-rows reduction. -/
theorem criterion (h : Instance x T Y G.length) (hu : ∀ i j, 0 ≤ U i j) (p : ℚ) :
    ∃ C : Finset (Candidate x T), C.card ≤ budget (Fintype.card V) T.card ∧
      ((∀ H ∈ C, ¬ H.Good Y U p) →
        ∃ i j ξ, Worst x T Y G.length U p ξ i j ∧
          ∀ v r, Table.PivotValid ((M.value i j v).arms s ξ r)) := by
  classical
  obtain ⟨F,hF⟩ := table_candidates h.shores h.strong
  let R := univ.image F
  have card : R.card ≤ T.card * T.card :=
    card_image_le.trans (by simp)
  by_cases ht : ∀ e, ¬ (F e).Good Y U p
  swap
  · exact ⟨R,card.trans (Nat.le_add_right _ _),fun bad =>
      (ht fun e => bad _ (mem_image_of_mem F (mem_univ e))).elim⟩
  obtain ⟨i,j,ξ,w⟩ := table_failure h.nonneg h.length hu hF ht
  have he := Trials.family (fun v => two_directions input output M h i j v ξ)
  rw [Fintype.card_coe] at he
  obtain ⟨S,hs,valid⟩ := he
  refine ⟨R ∪ S,(card_union_le _ _).trans (Nat.add_le_add card hs),
    fun bad => ⟨i,j,ξ,w,valid fun H hH => w.failed H (bad H (mem_union_right _ hH))⟩⟩

/-- Check the finite list if the graph-to-rows argument rules out a
simultaneous failure. -/
theorem choose_walk (h : Instance x T Y G.length) (hu : ∀ i j, 0 ≤ U i j) (p : ℚ)
    (exclude : ∀ i j ξ, Worst x T Y G.length U p ξ i j →
      (∀ v r, Table.PivotValid ((M.value i j v).arms s ξ r)) → False) :
    ∃ C : Finset (Candidate x T), C.card ≤ budget (Fintype.card V) T.card ∧
      ∃ H ∈ C, H.Good Y U p := by
  obtain ⟨C,hC,fail⟩ := criterion input output M h hu p
  refine ⟨C,hC,?_⟩
  by_contra! no
  obtain ⟨i,j,ξ,w,pivots⟩ := fail no
  exact exclude i j ξ w pivots

end ATSP.Local
