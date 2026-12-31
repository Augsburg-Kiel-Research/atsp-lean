/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.SubtreeLP
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Improving a minimal tight upper cut

If lower flow enters D in excess of the entire exit from T, some positive
lower path from D to D reenters it. We find it by closing D under lower
reachability and comparing two cuts. No decomposition into paths is used. -/

@[expose] public section
namespace ATSP.Subtree
open Finset Prices Relation

variable {V : Type*} [Fintype V] [DecidableEq V] {x φ y : Amount V} {T : Finset V}

theorem in_mono {S D : Finset V} (hx : ∀ a, 0 ≤ x a)
    (dom : ∀ i j, 0 < x (i,j) → i ∉ S → j ∈ S → i ∉ D ∧ j ∈ D) :
    incoming x S ≤ incoming x D := by
  rw [← incoming_eq, ← incoming_eq]
  refine sum_le_sum ?_
  rintro ⟨i,j⟩ _
  rcases (hx (i,j)).eq_or_lt with he|he
  · simp [← he]
  apply mul_le_mul_of_nonneg_left _ he.le
  unfold enters
  split
  · next h =>
    have hh := dom i j he h.2 h.1
    simp [hh.1, hh.2]
  · split <;> simp

theorem in_submod (hx : ∀ a, 0 ≤ x a) (S D : Finset V) :
    incoming x (S ∩ D) + incoming x (S ∪ D) ≤ incoming x S + incoming x D := by
  simp only [← incoming_eq, ← sum_add_distrib, ← mul_add]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (enters_submodular _ _ _) (hx e)

theorem minimal {b : ℚ} (h : Good T x φ y b) (hne : (tight T x y b).Nonempty) :
    ∃ D ∈ tight T x y b, Strong (x-y) D.val ∧ ∀ F ∈ tight T x y b,
      Disjoint D.val F.val ∨ D.val ⊆ F.val := by
  classical
  obtain ⟨D,hD,hm⟩ := exists_min_image (tight T x y b) (fun D => D.val.card) hne
  have hn (a) : 0 ≤ (x-y) a := sub_nonneg.mpr (h.1.upper a)
  have sub (S : Finset V) (ne : S.Nonempty) (le : S ⊆ D.val) (v : incoming (x-y) S ≤ b) :
      D.val ⊆ S := by
    let A : Part T := ⟨S,ne,Subset.trans le D.property.2⟩
    have hh := hm A (mem_tight.mpr (le_antisymm v (h.2 A)))
    exact fun i hi => (eq_of_subset_of_card_le le hh).symm ▸ hi
  refine ⟨D,hD,?_,?_⟩
  · intro u hu v hv
    let R (i j : V) := i ∈ D.val ∧ j ∈ D.val ∧ 0 < (x-y) (i,j)
    let S := D.val.filter fun i => ReflTransGen R i v
    have le : incoming (x-y) S ≤ incoming (x-y) D.val := by
      apply in_mono hn
      intro i j he hi hj
      have ⟨ht,hr⟩ := mem_filter.mp hj
      exact ⟨fun h => hi (mem_filter.mpr ⟨h,hr.head (show R i j from ⟨h,ht,he⟩)⟩),ht⟩
    have inc := sub S ⟨v,mem_filter.mpr ⟨hv,.refl⟩⟩ (filter_subset _ _)
      (le.trans_eq (mem_tight.mp hD))
    exact (mem_filter.mp (inc hu)).2
  · intro F hF
    by_cases hd : Disjoint D.val F.val
    · exact .inl hd
    let U : Part T := ⟨D.val ∪ F.val,D.property.1.mono subset_union_left,
      union_subset D.property.2 F.property.2⟩
    have e := in_submod hn D.val F.val
    rw [mem_tight.mp hD,mem_tight.mp hF] at e
    have hi : b ≤ incoming (x-y) (D.val ∪ F.val) := h.2 U
    exact .inr (Subset.trans (sub _ (not_disjoint_iff_nonempty_inter.mp hd)
      inter_subset_left (by linarith)) inter_subset_right)

def edge (y : Amount V) (T : Finset V) (i j : V) : Prop :=
  i ∈ T ∧ j ∈ T ∧ 0 < y (i,j)

/-- An actual lower excursion including the specified last arc. -/
theorem excursion (hn : ∀ a, 0 ≤ y a) (hb : ∀ i ∈ T, 0 ≤ div y i)
    {D : Finset V} (hd : D ⊆ T) (hex : outgoing y T < incoming y D) :
    ∃ u ∈ D, ∃ i ∉ D, ∃ j ∈ D, ReflTransGen (edge y T) u i ∧ edge y T i j := by
  classical
  let S := T.filter fun i => ∃ u ∈ D, ReflTransGen (edge y T) u i
  have st : S ⊆ T := filter_subset _ _
  have ds : D ⊆ S := fun i hi => mem_filter.mpr ⟨hd hi, i,hi,.refl⟩
  have out : outgoing y S ≤ outgoing y T := by
    change incoming (Rank.rev y) S ≤ incoming (Rank.rev y) T
    apply in_mono (fun _ => hn _)
    intro i j he hi hj
    refine ⟨fun hit => hi (mem_filter.mpr ⟨hit,?_⟩), st hj⟩
    obtain ⟨ht,u,hu,hr⟩ := mem_filter.mp hj
    exact ⟨u,hu,hr.tail (show edge y T j i from ⟨ht,hit,he⟩)⟩
  have io : incoming y S ≤ outgoing y S := by
    rw [← sub_nonneg, ← sum_div]
    exact sum_nonneg fun i hi => hb i (st hi)
  by_contra hf
  refine hex.not_ge (le_trans ?_ (io.trans out))
  apply in_mono hn
  intro i j he hi hj
  refine ⟨fun h => ?_,ds hj⟩
  obtain ⟨ht,u,hu,hr⟩ := mem_filter.mp h
  exact hf ⟨u,hu,i,hi,j,hj,hr,ht,hd hj,he⟩


open Cslib.Algorithms.Lean.MaxFlow

/-- A nonnegative path vector. Its magnitude is immaterial, since the LP
will choose the common perturbation size. -/
structure Trace (T : Finset V) (x : Amount V) (s t : V) (p : Amount V) : Prop where
  nn : ∀ a, 0 ≤ p a
  along : ∀ a, 0 < p a → edge x T a.1 a.2
  net : ∀ i, div p i = (if i = s then 1 else 0) - (if i = t then 1 else 0)

variable {s i j : V} {p : Amount V}

theorem Trace.extend (h : Trace T x s i p) (e : edge x T i j) :
    Trace T x s j (p + Pi.single (i,j) 1) := by
  refine ⟨fun a => add_nonneg (h.nn _) ?_,fun a ha => ?_,fun v => ?_⟩
  · simp only [Pi.single_apply]; split <;> simp
  · by_cases eq : a = (i,j)
    · subst a; exact e
    · exact h.along a (by simpa [Pi.single_apply,eq] using ha)
  · change realNetOut _ v = _
    rw [realNetOut_add,realNetOut_single]
    exact (congrArg (· + ((if v = i then 1 else 0) - (if v = j then 1 else 0)))
      (h.net v)).trans (sub_add_sub_cancel _ _ _)

theorem trace (h : ReflTransGen (edge x T) s i) : ∃ p, Trace T x s i p := by
  induction h with
  | refl => exact ⟨0,fun _ => le_rfl,fun _ he => (lt_irrefl _ he).elim,by simp [div]⟩
  | tail _ e ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨_,hp.extend e⟩

theorem Trace.no_entry (h : Trace T x s i p) {S : Finset V}
    (hs : Disjoint T S ∨ T ⊆ S) : incoming p S = 0 := by
  apply sum_eq_zero
  intro j hj
  apply sum_eq_zero
  intro k hk
  rcases (h.nn (k,j)).eq_or_lt with he|he
  · exact he.symm
  obtain ⟨a,b,_⟩ := h.along _ he
  rcases hs with dis|sub
  · exact (disjoint_left.mp dis b hj).elim
  · exact ((mem_sdiff.mp hk).2 (sub a)).elim

theorem raise_cut {b : ℚ} (h : Good T x φ y b) (D : Part T) (hD : D ∈ tight T x y b)
    (sc : Strong (x-y) D.val) (lam : ∀ F ∈ tight T x y b,
      Disjoint D.val F.val ∨ D.val ⊆ F.val)
    (hb : ∀ i ∈ T, 0 ≤ div y i) (hex : outgoing y T < incoming y D.val) :
    ∃ z, Good T x φ z b ∧ tight T x z b ⊂ tight T x y b := by
  obtain ⟨u,hu,i,hi,j,hj,hr,e⟩ := excursion h.1.lower hb D.property.2 hex
  obtain ⟨p₀,hp₀⟩ := trace hr
  let p := p₀ + Pi.single (i,j) 1
  have hp : Trace T y u j p := hp₀.extend e
  have hr' : ReflTransGen (edge (x-y) D.val) u j := sc _ hu _ hj
  obtain ⟨q,hq⟩ := trace hr'
  have hn (S : Finset V) : 0 ≤ incoming p S :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => hp.nn _
  have ep : 0 < incoming p D.val := by
    have pos : 0 < p (i,j) := by
      simpa [p] using add_pos_of_nonneg_of_pos (hp₀.nn (i,j)) zero_lt_one
    apply pos.trans_le
    exact (single_le_sum (f := fun k => p (k,j)) (fun k _ => hp.nn _)
      (mem_sdiff.mpr ⟨mem_univ i,hi⟩)).trans
        (single_le_sum (f := fun j => ∑ k ∈ univ \ D.val, p (k,j))
          (fun _ _ => sum_nonneg fun _ _ => hp.nn _) hj)
  refine improve h D hD (p-q) (fun a ha => ?_) (fun v => ?_) (fun a ha => ?_)
    (fun a ha => ?_) (fun F hF => ?_) ?_
  · have zp : p a = 0 := (hp.nn a).eq_or_lt.elim Eq.symm fun pos =>
      (ha ⟨(hp.along a pos).1,(hp.along a pos).2.1⟩).elim
    have zq : q a = 0 := (hq.nn a).eq_or_lt.elim Eq.symm fun pos =>
      (ha ⟨D.property.2 (hq.along a pos).1,D.property.2 (hq.along a pos).2.1⟩).elim
    exact sub_eq_zero.mpr (zp.trans zq.symm)
  · have eq : div (p - q) v = div p v - div q v := by
      simp only [div, Pi.sub_apply, sum_sub_distrib]; ring
    rw [eq,hp.net,hq.net,sub_self]
  · apply sub_nonpos.mpr
    rcases (hp.nn a).eq_or_lt with he|he
    · exact he.ge.trans (hq.nn a)
    · exact ((hp.along a he).2.2.ne' ha).elim
  · apply sub_nonneg.mpr
    rcases (hq.nn a).eq_or_lt with he|he
    · exact he.ge.trans (hp.nn a)
    · exact ((hq.along a he).2.2.ne' (sub_eq_zero.mpr ha.symm)).elim
  · rw [in_sub,hq.no_entry (lam F hF),sub_zero]
    exact hn _
  · rw [in_sub,hq.no_entry (.inr Subset.rfl),sub_zero]
    exact ep


/-- Lemma 3, with no restriction on the exit mass. All the upper cut
inequalities hold at one and the same new lower flow. -/
theorem adjust (hx : TourFeasible x) (hφ : ∀ a, 0 ≤ φ a) (hu : ∀ a, φ a ≤ x a)
    (ht : T.Nonempty) (hp : T ≠ univ) (hb : ∀ i ∈ T, 0 ≤ div φ i) :
    ∃ y, Good T x φ y (1 - outgoing φ T) := by
  obtain ⟨y,b,hy,ne,hm⟩ := best ht hφ hu
  suffices 1 - outgoing φ T ≤ b from ⟨y,hy.1,fun D => this.trans (hy.2 D)⟩
  by_contra! h
  obtain ⟨D,hD,sc,lam⟩ := minimal hy ne
  have cut := hx.cut D.val D.property.1 (fun he =>
    hp (Subset.antisymm (subset_univ T) (he ▸ D.property.2)))
  have he := mem_tight.mp hD
  rw [in_sub] at he
  have ex : outgoing y T < incoming y D.val := by rw [hy.1.exit]; linarith
  obtain ⟨u,hu,lt⟩ := raise_cut hy D hD sc lam
    (fun i hi => (hb i hi).trans_eq (hy.1.balance i).symm) ex
  exact hm u hu lt

/-- A low block forces high reverse exits on *every* nonempty subblock.
Restoring the original rank constraints uses only constancy of rank in T. -/
theorem low {rank : V → ℕ} {N : Finset V} (hx : TourFeasible x) (sp : Rank.Split rank N x φ)
    (ht : T.Nonempty) (hp : T ≠ univ) (hs : T ⊆ N)
    (localRank : ∀ i ∈ T, ∀ j ∈ T, rank i = rank j) (hlt : outgoing φ T < 1/2) :
    ∃ y, Fixed T x φ y ∧ Rank.Split rank N x y ∧
      Rank.Split rank N (Rank.rev x) (Rank.rev (x-y)) ∧
      ∀ D : Part T, 1/2 < outgoing (Rank.rev (x-y)) D.val := by
  obtain ⟨y,hy,cut⟩ := adjust hx sp.nonneg sp.le ht hp (fun i hi => sp.divergence i (hs hi))
  have sp' : Rank.Split rank N x y := by
    refine ⟨hy.lower,hy.upper,fun i j he => ?_,fun i j he => ?_,
      fun i hi => (sp.divergence _ hi).trans_eq (hy.balance i).symm⟩
    · exact (hy.same _ fun h => he.ne (localRank i h.1 j h.2)).trans (sp.increasing i j he)
    · exact (hy.same _ fun h => he.ne (localRank j h.2 i h.1)).trans (sp.decreasing i j he)
  exact ⟨y,hy,sp',sp'.reversed hx,fun D =>
    lt_of_lt_of_le (by linarith : 1/2 < 1 - outgoing φ T) (cut D)⟩

end ATSP.Subtree
