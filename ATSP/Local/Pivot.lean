/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Pairs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # From the path lists to all pivot hypotheses in the tour certificate

`Side` holds one family's port estimate and a farthest endpoint. The two
families use opposite graph orientations. No choices depend on the
particular pivot multiplier or its terms.
-/

@[expose] public section
namespace ATSP.Local
open Finset ATSP.Path Scale.Ports Certificate.Tour Rank

variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset V} {v i s : V}
    {x : Amount V} {A : Finset (Finset V)} {Y : A → ℚ} {H L : View V}
    {a b F J ξ : ℚ} {P Q : Bundle V}

/-- One side of a pivot, oriented from the exterior toward v. -/
structure Side (x : Amount V) (T : Finset V) (v : V) (Y : A → ℚ) (P : Bundle V)
    (a F : ℚ) where
  valid : Valid x T v A P
  D : V → ℚ
  nn : ∀ i ∈ T, 0 ≤ D i
  low : ∀ s l, Legal x T v A s l → 1 - a - D s ≤ fare Y s l
  mean : gain (deficit P D) P.weight ≤ F
  far : V
  trail : List V
  path : Legal x T v A far trail
  zero : D far = 0

def Side.named (p : Side x T v Y P a F) (s : V) (l : List V) : Prop :=
  (s = p.far ∧ l = p.trail) ∨ ∃ i, s = (P.row i).start ∧ l = (P.row i).tail

def Side.bit (p : Side x T v Y P a F) (R : A) : ℤ :=
  if Disjoint (p.far :: p.trail).toFinset R.val then 0 else 1

variable (p : Side x T v Y P a F) (q : Side (rev x) T v Y Q b J)

theorem Side.bit_binary (R : A) : p.bit R = 0 ∨ p.bit R = 1 := by
  unfold bit
  split <;> simp

theorem Side.bit_eq (R : A) : (p.bit R : ℚ) = see p.far p.trail R.val := by
  unfold bit see hit
  split <;> simp

theorem Side.extreme_bound (hy : ∀ R, 0 ≤ Y R) :
    1 - a ≤ weighted Y (see p.far p.trail) := by
  have cmp := p.low _ _ p.path
  have nn : 0 ≤ weighted Y (central v) := sum_nonneg fun R _ =>
    mul_nonneg (hy _) (by unfold central; split <;> simp)
  rw [p.zero,sub_zero] at cmp
  linarith only [cmp,p.path.price hy,nn]

def Failures (p : Side x T v Y P a F) (q : Side (rev x) T v Y Q b J) (ξ : ℚ) :=
  ∀ s l, p.named s l → ∀ t m, q.named t m →
    joined Y (see s l) (see t m) (fare Y s l) (fare Y t m) ≤ K + ξ

theorem Failures.swap (bad : Failures p q ξ) : Failures q p ξ := by
  intro t m ht s l hs
  rw [joined_comm]
  exact bad _ _ hs _ _ ht

theorem pair_bounds (hy : ∀ R, 0 ≤ Y R) (bad : Failures p q ξ) :
    paired Y (virtual v P.visit) (virtual v Q.visit) ≤ K+ξ ∧
    paired Y (virtual v P.visit) (see q.far q.trail) ≤ K+ξ ∧
    paired Y (see p.far p.trail) (virtual v Q.visit) ≤ K+ξ ∧
    paired Y (see p.far p.trail) (see q.far q.trail) ≤ K+ξ := by
  have test {s l t m} (hs : p.named s l) (ht : q.named t m)
      (hl : Legal x T v A s l) (hm : Legal (rev x) T v A t m)
      {r u : View V} (hr : r = see s l ∨ r = virtual v (see s l))
      (hu : u = see t m ∨ u = virtual v (see t m)) : paired Y r u ≤ K+ξ :=
    (paired_le hy (see_covers hl.route A) (see_covers hm.route A)
      (hl.price hy) (hm.price hy) hr hu).trans (bad s l hs t m ht)
  have pe : p.named p.far p.trail := .inl ⟨rfl,rfl⟩
  have qe : q.named q.far q.trail := .inl ⟨rfl,rfl⟩
  have pm (i) : p.named (P.row i).start (P.row i).tail := .inr ⟨i,rfl,rfl⟩
  have qm (i) : q.named (Q.row i).start (Q.row i).tail := .inr ⟨i,rfl,rfl⟩
  refine ⟨p.valid.paired_bound _ _ _ (fun i => ?_),
    p.valid.paired_bound _ _ _ (fun i => ?_),?_,test pe qe p.path q.path (.inl rfl) (.inl rfl)⟩
  · rw [paired_swap]
    refine q.valid.paired_bound _ _ _ (fun j => ?_)
    rw [paired_swap]
    exact test (pm i) (qm j) (p.valid.legal i) (q.valid.legal j) (.inr rfl) (.inr rfl)
  · exact test (pm i) qe (p.valid.legal i) q.path (.inr rfl) (.inl rfl)
  · rw [paired_swap]
    refine q.valid.paired_bound _ _ _ (fun j => ?_)
    rw [paired_swap]
    exact test pe (qm j) p.path (q.valid.legal j) (.inl rfl) (.inr rfl)

/-- All inequalities (14)–(16) in the exact interface consumed by the
rational elimination theorem. -/
theorem hypotheses {d : Arms}
    (l : Side x T v Y P d.a d.F) (r : Side (rev x) T v Y Q d.b d.J)
    (hs : Shores x T A) (he : ∀ R ∈ A, R.Nonempty) (hy : ∀ R, 0 ≤ Y R)
    (pair : ∀ R ∈ A, v ∉ R → P.visit R + Q.visit R ≤ 1)
    (portion : Portions P l.D d.F d.C)
    (bad : Failures l r d.xi)
    (tests : ∀ s m, r.named s m → Tested x T v Y (see s m) (fare Y s m) d.xi) :
    Hypotheses Y (fun R => virtual v P.visit R.val) (fun R => virtual v Q.visit R.val)
      r.bit l.bit d := by
  obtain ⟨pq,pi,jq,ji⟩ := pair_bounds l r hy bad
  refine ⟨hy,fun R => ?_,fun R => ?_,fun R => ?_,r.bit_binary,l.bit_binary,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold virtual
    split
    · norm_num
    · exact l.valid.visit_nn _
  · unfold virtual
    split
    · norm_num
    · exact r.valid.visit_nn _
  · unfold virtual
    split
    · norm_num
    · exact pair _ R.property ‹_›
  · have h := l.valid.weighted_bound hy l.low l.mean
    unfold weighted at h
    simp only [Holds,mul_neg,sum_neg_distrib]
    linarith only [h]
  · have h := r.valid.weighted_bound hy r.low r.mean
    unfold weighted at h
    simp only [Holds,mul_neg,sum_neg_distrib]
    linarith only [h]
  · have h := r.extreme_bound hy
    unfold weighted at h
    simp only [Holds,r.bit_eq,mul_neg,sum_neg_distrib]
    linarith only [h]
  · have h := l.extreme_bound hy
    unfold weighted at h
    simp only [Holds,l.bit_eq,mul_neg,sum_neg_distrib]
    linarith only [h]
  · unfold Holds
    unfold paired weighted at pq
    linarith only [pq]
  · simp only [Holds,r.bit_eq]
    unfold paired weighted at pi
    linarith only [pi]
  · simp only [Holds,l.bit_eq]
    unfold paired weighted at jq
    linarith only [jq]
  · simp only [Holds,l.bit_eq,r.bit_eq]
    unfold paired weighted at ji
    linarith only [ji]
  · intro t ht
    let σ := if t.useI then see r.far r.trail else virtual v Q.visit
    have ch : σ = see r.far r.trail ∨ σ = virtual v Q.visit := by unfold σ; split <;> simp
    have bd : t.bound d = d.F ∨ t.bound d = d.C ∨
        t.bound d = d.C + (1-1/t.param)*(d.C-d.F) := by
      unfold Term.bound
      split <;> simp
    have hh := lemma_eight hs he hy l.valid r.valid pair l.nn
      ⟨_,l.path.route.start,l.zero⟩ l.low portion r.path
      (tests _ _ (.inl ⟨rfl,rfl⟩)) (fun i => tests _ _ (.inr ⟨i,rfl,rfl⟩)) ht bd ch
    change t.offset d + _ ≤ 0
    have eq (R : A) :
        t.column (virtual v Q.visit R.val) (r.bit R) =
        col t.param (virtual v Q.visit) σ R.val := by
      unfold Term.column col phi σ
      rw [r.bit_eq]
      split <;> rfl
    simp only [eq,Term.offset]
    unfold weighted at hh
    linarith only [hh]

end ATSP.Local
