/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Labels
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-! # A polynomial number of explicitly indexed tests, independent of c

A trial family certifies an implication from the common score bound (13)
to a specified conclusion. Unions add the bounds on the number of walks.
-/

@[expose] public section
namespace ATSP.Local
open Finset ATSP.Path Certificate.Tour Rank

variable {V I : Type*} [DecidableEq V] {T : Finset V} {x : Amount V}
    {A : Finset (Finset V)} {Y : A → ℚ} {v s t : V} {l m : List V} {ξ : ℚ}
    {n k : ℕ} {Z Z' : Prop}

def Trials (x : Amount V) (T : Finset V) (Y : A → ℚ) (ξ : ℚ) (n : ℕ) (Z : Prop) : Prop :=
  ∃ S : Finset (Candidate x T), S.card ≤ n ∧
    ((∀ H ∈ S, H.value Y ≤ K + ξ) → Z)

namespace Trials

theorem imp (h : Trials x T Y ξ n Z) (hz : Z → Z') : Trials x T Y ξ n Z' := by
  obtain ⟨S,hs,h⟩ := h
  exact ⟨S,hs,hz ∘ h⟩

theorem weaken (h : Trials x T Y ξ n Z) (le : n ≤ k) : Trials x T Y ξ k Z := by
  obtain ⟨S,hs,h⟩ := h
  exact ⟨S,hs.trans le,h⟩

theorem combine (h : Trials x T Y ξ n Z) (h' : Trials x T Y ξ k Z') :
    Trials x T Y ξ (n+k) (Z ∧ Z') := by
  classical
  obtain ⟨S,hs,u⟩ := h
  obtain ⟨R,hr,w⟩ := h'
  exact ⟨S ∪ R,(card_union_le _ _).trans (Nat.add_le_add hs hr),fun bad =>
    ⟨u (fun H hH => bad H (mem_union_left _ hH)),w (fun H hH => bad H (mem_union_right _ hH))⟩⟩

theorem family [Fintype I] {F : I → Prop} (h : ∀ i, Trials x T Y ξ n (F i)) :
    Trials x T Y ξ (Fintype.card I * n) (∀ i, F i) := by
  classical
  unfold Trials at h
  choose S hs he using h
  refine ⟨univ.biUnion S,?_,fun bad i => he i fun H hH =>
    bad H (mem_biUnion.mpr ⟨i,mem_univ _,hH⟩)⟩
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := univ) (fun i _ => hs i)

theorem reversed (h : Trials (rev x) T Y ξ n Z) : Trials x T Y ξ n Z := by
  classical
  obtain ⟨S,hs,he⟩ := h
  choose g eq _ _ using (fun H : Candidate (rev x) T => H.reverse Y)
  refine ⟨S.image g,card_image_le.trans hs,fun bad => he fun H hH => ?_⟩
  exact (eq H).symm.le.trans (bad _ (mem_image_of_mem g hH))

theorem joined_path (Y : A → ℚ) (ξ : ℚ) (p : Route x T s v l) (q : Route (rev x) T t v m) :
    Trials x T Y ξ 1 (joined Y (see s l) (see t m) (fare Y s l) (fare Y t m) ≤ K+ξ) := by
  obtain ⟨r,hr,he⟩ := join Y p q
  let H : Candidate x T := ⟨⟨s,p.start⟩,⟨t,q.start⟩,r,hr⟩
  exact ⟨{H},by simp,fun bad => he.symm.le.trans (bad H (mem_singleton_self _))⟩

theorem additional (hs : Shores x T A) (strong : Prices.Strong x T) (hv : v ∈ T)
    (hy : ∀ R, 0 ≤ Y R) (ξ : ℚ) (q : Route (rev x) T t v m) :
    Trials x T Y ξ T.card (Tested x T v Y (see t m) (fare Y t m) ξ) := by
  have hn (R) : 0 ≤ see t m R := hit_nonneg _ _ _
  obtain ⟨d⟩ := distances hs strong hv (imageWeight_nn hy hn)
  choose l hl eq using (fun i : T => d.witness i.val i.property)
  have he := family (fun i : T => joined_path Y ξ (hl i).route q)
  rw [Fintype.card_coe,Nat.mul_one] at he
  refine he.imp fun bad => ⟨d,fun s hs => ?_⟩
  exact ⟨_,hl ⟨s,hs⟩,eq ⟨s,hs⟩,bad ⟨s,hs⟩⟩

end Trials

variable [Fintype V] {P Q : Bundle V} {a b F J : ℚ}

namespace Side

def pick (p : Side x T v Y P a F) : Option (Fin P.n) → V × List V
  | none => (p.far,p.trail)
  | some i => ((P.row i).start,(P.row i).tail)

theorem pick_valid (p : Side x T v Y P a F) (i) :
    Legal x T v A (p.pick i).1 (p.pick i).2 := by
  cases i with
  | none => exact p.path
  | some j => exact p.valid.legal j

theorem picked (p : Side x T v Y P a F) (h : p.named s l) :
    ∃ i, p.pick i = (s,l) := by
  rcases h with ⟨rfl,rfl⟩|⟨i,rfl,rfl⟩
  · exact ⟨none,rfl⟩
  · exact ⟨some i,rfl⟩

end Side

theorem pair_trials (p : Side x T v Y P a F) (q : Side (rev x) T v Y Q b J) (ξ : ℚ) :
    Trials x T Y ξ ((P.n+1)*(Q.n+1)) (Failures p q ξ) := by
  have h := Trials.family fun i => Trials.family fun j =>
    Trials.joined_path Y ξ (p.pick_valid i).route (q.pick_valid j).route
  simp only [Fintype.card_option,Fintype.card_fin,Nat.mul_one] at h
  refine h.imp fun bad s l hp t m hq => ?_
  obtain ⟨i,hi⟩ := p.picked hp
  obtain ⟨j,hj⟩ := q.picked hq
  simpa only [hi,hj] using bad i j

theorem additional_trials (hs : Shores x T A) (strong : Prices.Strong x T)
    (hy : ∀ R, 0 ≤ Y R) (q : Side (rev x) T v Y Q b J) (ξ : ℚ) :
    Trials x T Y ξ ((Q.n+1)*T.card)
      (∀ s m, q.named s m → Tested x T v Y (see s m) (fare Y s m) ξ) := by
  have h := Trials.family fun i =>
    Trials.additional hs strong q.path.route.stop hy ξ (q.pick_valid i).route
  simp only [Fintype.card_option,Fintype.card_fin] at h
  refine h.imp fun bad s m hq => ?_
  obtain ⟨i,hi⟩ := q.picked hq
  simpa only [hi] using bad i

/-- One complete forward pivot, including its endpoint pair tests. -/
theorem pivot_trials {d : Arms}
    (l : Side x T v Y P d.a d.F) (r : Side (rev x) T v Y Q d.b d.J)
    (hs : Shores x T A) (he : ∀ R ∈ A, R.Nonempty) (hy : ∀ R, 0 ≤ Y R)
    (strong : Prices.Strong x T)
    (pair : ∀ R ∈ A, v ∉ R → P.visit R + Q.visit R ≤ 1)
    (portion : Portions P l.D d.F d.C) :
    Trials x T Y d.xi ((P.n+1)*(Q.n+1)+(Q.n+1)*T.card) (Table.PivotValid d) :=
  ((pair_trials l r d.xi).combine (additional_trials hs strong hy r d.xi)).imp fun h =>
    Table.pivot_valid_of_prices (hypotheses l r hs he hy pair portion h.1 h.2)

end ATSP.Local
