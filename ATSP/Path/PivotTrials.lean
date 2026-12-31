/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Overlap
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # One polynomial family of simple and concatenated walks -/

@[expose] public section
namespace ATSP.Path.Short
open Finset ATSP.Local Rank

variable {V I : Type*} [DecidableEq V] {T : Finset V} {s t v : V} {l m : List V}
    {x : Amount V} {A : Finset (Finset V)} {Y : A → ℚ} {ξ : ℚ} {n : ℕ} {Z Z' : Prop}

def score (Y : A → ℚ) (s : V) (l : List V) := B * weighted Y (see s l) - fare Y s l

theorem join (Y : A → ℚ) (p : Route x T s v l) (q : Route (rev x) T t v m) :
    ∃ r, Route x T s t r ∧ score Y s r = joined Y (see s l) (see t m)
      (fare Y s l) (fare Y t m) := by
  obtain ⟨w,hw,eq,hcost⟩ := reverse_cost Y q
  have he : see v w = see t m := by
    funext R
    simp only [see,hit,eq,List.toFinset_reverse]
  refine ⟨_,p.append hw,?_⟩
  unfold score joined fare
  rw [path_union p,he,p.walk.charge_append]
  unfold fare at hcost
  rw [hcost]

theorem table_score (hy : ∀ R, 0 ≤ Y R) (h : Legal x T t A s l) :
    K * fare Y s l ≤ score Y s l := by
  have nn : 0 ≤ weighted Y (central t) :=
    sum_nonneg fun _ _ => mul_nonneg (hy _) (by unfold central; split <;> simp)
  have le := h.price hy
  unfold score B K
  linarith only [nn,le]

def value (H : Candidate x T) (Y : A → ℚ) := score Y H.start H.trail

def Trials (x : Amount V) (T : Finset V) (Y : A → ℚ) (ξ : ℚ) (n : ℕ) (Z : Prop) : Prop :=
  ∃ S : Finset (Candidate x T), S.card ≤ n ∧
    ((∀ H ∈ S, value H Y ≤ K + ξ) → Z)

namespace Trials

theorem imp (h : Trials x T Y ξ n Z) (hz : Z → Z') : Trials x T Y ξ n Z' := by
  obtain ⟨S,hs,h⟩ := h
  exact ⟨S,hs,hz ∘ h⟩

theorem family [Fintype I] {F : I → Prop} (h : ∀ i, Trials x T Y ξ n (F i)) :
    Trials x T Y ξ (Fintype.card I * n) (∀ i, F i) := by
  classical
  unfold Trials at h
  choose S hs he using h
  refine ⟨univ.biUnion S,?_,fun bad i => he i fun H hH =>
    bad H (mem_biUnion.mpr ⟨i,mem_univ _,hH⟩)⟩
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := univ) (fun i _ => hs i)

theorem joined_path (Y : A → ℚ) (ξ : ℚ) (p : Route x T s v l) (q : Route (rev x) T t v m) :
    Trials x T Y ξ 1 (joined Y (see s l) (see t m) (fare Y s l) (fare Y t m) ≤ K+ξ) := by
  obtain ⟨r,hr,he⟩ := join Y p q
  let H : Candidate x T := ⟨⟨s,p.start⟩,⟨t,q.start⟩,r,hr⟩
  exact ⟨{H},by simp,fun bad => he.symm.le.trans (bad H (mem_singleton_self _))⟩

end Trials

variable [Fintype V] {P Q : Bundle V} {a b F J : ℚ}

theorem pair_trials (p : Side x T v Y P a F) (q : Side (rev x) T v Y Q b J) (ξ : ℚ) :
    Trials x T Y ξ ((P.n+1)*(Q.n+1)) (Failures p q ξ) := by
  have h := Trials.family fun i => Trials.family fun j =>
    Trials.joined_path Y ξ (p.pick_valid i).route (q.pick_valid j).route
  simp only [Fintype.card_option,Fintype.card_fin,Nat.mul_one] at h
  refine h.imp fun bad s l hp t m hq => ?_
  obtain ⟨i,hi⟩ := p.picked hp
  obtain ⟨j,hj⟩ := q.picked hq
  simpa only [hi,hj] using bad i j

open ATSP.Certificate.Tour
variable {O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] {r : Scales.Row}
    {L : Table.Labels I T r} {R : Table.Labels O T r} {G : Table.Geometry T}

def point {U : Type*} {L : Table.Labels I U r} {R : Table.Labels O U r} {G : Table.Geometry U}
    (M : Table.Model L R G) (v : U) : Point :=
  ⟨1-G.inMax v,1-G.outMax v,(M.input v).F,(M.output v).F⟩

def card (n : ℕ) := (n*n+2)*(n*n+2)

theorem at_vertex (input : Labels x T L.loc L.total) (output : Labels (rev x) T R.loc R.total)
    (M : Table.Model L R G) (h : Instance x T Y G.length) (v : T) (ξ : ℚ) :
    Trials x T Y ξ (card (Fintype.card V)) ((point M v).Rows ξ) := by
  obtain ⟨P,Q,hp,hq,pair⟩ := lemma_six h.tour h.proper v.property h.shores h.tight
  obtain ⟨l,_⟩ := side h.shores h.strong h.length hp input
    (M.input_bound v v v) (M.input_far v v v) (M.input_marginals v v v)
  obtain ⟨r,_⟩ := side h.shores.reversed (reversed_strong h.strong) h.length.reverse hq output
    (M.output_bound v v v) (M.output_far v v v) (M.output_marginals v v v)
  obtain ⟨S,hs,hb⟩ := pair_trials l r ξ
  refine ⟨S,hs.trans (Nat.mul_le_mul (Nat.add_le_add_right hp.size 1)
    (Nat.add_le_add_right hq.size 1)),fun bad => ?_⟩
  exact rows l r h.nonneg pair (hb bad)

def succeeds (H : Candidate x T) (Y : A → ℚ) (U : T → T → ℚ) :=
  2 + rate - U H.start H.stop ≤ value H Y

def familySize (n m : ℕ) := m*m + m*card n

theorem sufficient (input : Labels x T L.loc L.total) (output : Labels (rev x) T R.loc R.total)
    (M : Table.Model L R G) (h₀ : Instance x T Y G.length) (U : T → T → ℚ)
    (impossible : ∀ (i j : T) (ξ : ℚ), 0 ≤ ξ → U i j = h - ξ →
      (∀ a b, U a b ≤ h + K * (1-G.length a b)) →
      (∀ v, (point M v).Rows ξ) → False) :
    ∃ C : Finset (Candidate x T), C.card ≤ familySize (Fintype.card V) T.card ∧
      ∃ H ∈ C, succeeds H Y U := by
  classical
  obtain ⟨F,hF⟩ := table_candidates h₀.shores h₀.strong
  let S := univ.image F
  have hc : S.card ≤ T.card*T.card := card_image_le.trans (by simp)
  by_cases ok : ∃ a, succeeds (F a) Y U
  · obtain ⟨a,ha⟩ := ok
    exact ⟨S,hc.trans (Nat.le_add_right _ _),_,mem_image_of_mem F (mem_univ a),ha⟩
  push Not at ok
  have other (a b) : U a b ≤ h + K * (1-G.length a b) := by
    obtain ⟨hs,ht,leg⟩ := hF (a,b)
    have bad := lt_of_not_ge (ok (a,b))
    unfold value at bad
    rw [hs,ht] at bad
    have low := h₀.length.lower a b _ leg.route
    have le := table_score h₀.nonneg leg
    unfold K at le
    unfold rate at bad
    unfold h K
    linarith only [bad,le,low]
  obtain ⟨a,b,eq⟩ := h₀.length.diameter
  obtain ⟨⟨i,j⟩,_,min⟩ := exists_min_image univ (fun e : T × T => U e.1 e.2)
    ⟨(a,b),mem_univ _⟩
  have least (s t) : U i j ≤ U s t := min (s,t) (mem_univ _)
  let ξ := h - U i j
  have nn : 0 ≤ ξ := by
    have le := other a b
    rw [eq,sub_self,mul_zero,add_zero] at le
    exact sub_nonneg.mpr ((least a b).trans le)
  have he := Trials.family (fun v => at_vertex input output M h₀ v ξ)
  rw [Fintype.card_coe] at he
  obtain ⟨W,hw,valid⟩ := he
  refine ⟨S ∪ W,(card_union_le _ _).trans (Nat.add_le_add hc hw),?_⟩
  by_contra! no
  refine impossible i j ξ nn (by unfold ξ; ring) other (valid fun H hH => ?_)
  have lt := lt_of_not_ge (no H (mem_union_right _ hH))
  unfold rate at lt
  unfold ξ h K
  linarith only [lt,least H.start H.stop]

end ATSP.Path.Short
