/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Walks
public import ATSP.Network.Realization
public import ATSP.Network.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Decomposing the inward part of a flow for Appendix A

The unit flow is computed in the original graph. On the block we need
only its divergences and nonnegativity. Each extracted path starts with
one actual crossing arc. No matching of artificial exterior vertices is
required.
-/

@[expose] public section
namespace ATSP.Local
open Finset Path Network Prices

structure Piece (V : Type*) where
  outside : V
  start : V
  tail : List V

variable {V : Type*} [DecidableEq V] {T R : Finset V} {v i j : V} {p : Piece V}
    {x f g : Amount V} {m : ℚ}

def Piece.label (p : Piece V) : V × V := (p.outside,p.start)

def Piece.arcs (p : Piece V) : Amount V := visits p.outside (p.start :: p.tail)

def Piece.indicator (p : Piece V) (R : Finset V) := hit R p.start p.tail

structure Inward (f : Amount V) (T : Finset V) (v : V) (p : Piece V) : Prop where
  exterior : p.outside ∉ T
  port : 0 < f p.label
  inside : Route f T p.start v p.tail

omit [DecidableEq V] in
theorem Inward.mono (h : Inward f T v p) (le : ∀ a, f a ≤ x a) : Inward x T v p := by
  refine ⟨h.exterior,h.port.trans_le (le _),⟨⟨?_,h.inside.walk.2⟩,h.inside.stays⟩⟩
  exact h.inside.walk.1.imp (fun _ _ hp => hp.trans_le (le _))

theorem Piece.nn (p : Piece V) (a : V × V) : 0 ≤ p.arcs a :=
  (visits_integral _ _).nonneg _

theorem Piece.used (p : Piece V) : 1 ≤ p.arcs p.label := by
  rw [Piece.arcs,visits,Pi.add_apply,Piece.label,Pi.single_eq_same]
  exact le_add_of_nonneg_right ((visits_integral _ _).nonneg _)

private theorem follows {s t : V} {l : List V} (h : SupportWalk f s t l)
    (a : V × V) (ha : 0 < visits s l a) : 0 < f a := by
  induction l generalizing s with
  | nil => simp [visits] at ha
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.isChain_cons_cons.mp h.1
    by_cases he : a = (s,i)
    · exact he.symm ▸ hi
    · exact ih (s := i) ⟨hl,h.2⟩ (by simpa [visits,he] using ha)

theorem Inward.along (h : Inward f T v p) {a : V × V} (ha : 0 < p.arcs a) : 0 < f a :=
  follows (s := p.outside) (t := v) (l := p.start :: p.tail)
    ⟨List.isChain_cons_cons.mpr ⟨h.port,h.inside.walk.1⟩,h.inside.walk.2⟩ a ha

variable [Fintype V]

structure Demand (f : Amount V) (T : Finset V) (v : V) (m : ℚ) : Prop where
  nn : ∀ a, 0 ≤ f a
  net : ∀ i ∈ T, div f i = if i = v then -m else 0

theorem Demand.cut (h : Demand f T v m) (hr : R ⊆ T) :
    outgoing f R - incoming f R = if v ∈ R then -m else 0 := by
  rw [← sum_div,sum_congr rfl fun i hi => h.net i (hr hi)]
  simp

/-- Some port reaches the target inside the block. -/
theorem Demand.path (h : Demand f T v m) (hv : v ∈ T) (hp : 0 < m) :
    ∃ p, Inward f T v p ∧ (p.start :: p.tail).Nodup := by
  classical
  let R := T.filter fun i => InSet f T i v
  have vr : v ∈ R := mem_filter.mpr ⟨hv,.refl⟩
  have eq := h.cut (show R ⊆ T from filter_subset _ _)
  rw [ite_eq_left vr] at eq
  have nn : 0 ≤ outgoing f R := sum_nonneg fun _ _ => sum_nonneg fun _ _ => h.nn _
  have pos : 0 < incoming f R := by linarith
  have some_pos (S : Finset V) (w : V → ℚ) (hw : 0 < ∑ i ∈ S, w i) : ∃ i ∈ S, 0 < w i := by
    by_contra! hle
    exact hw.not_ge (sum_nonpos hle)
  obtain ⟨j,hj,hj'⟩ := some_pos R (fun j => ∑ i ∈ univ \ R, f (i,j)) pos
  obtain ⟨i,hi,he⟩ := some_pos _ (fun i => f (i,j)) hj'
  obtain ⟨jt,jv⟩ := mem_filter.mp hj
  have out : i ∉ T := fun hit => (mem_sdiff.mp hi).2
    (mem_filter.mpr ⟨hit,jv.head ⟨hit,jt,he⟩⟩)
  obtain ⟨l,hl⟩ := route_of_reach jt jv
  obtain ⟨w,hw,nd,_⟩ := hl.prune
  exact ⟨⟨i,j,w⟩,⟨out,he,hw⟩,nd⟩

theorem Inward.net (h : Inward f T v p) (hi : i ∈ T) :
    div p.arcs i = if i = v then -1 else 0 := by
  have hu : i ≠ p.outside := fun he => h.exterior (he ▸ hi)
  have he : finish p.outside (p.start :: p.tail) = v := h.inside.walk.2
  rw [Piece.arcs,visits_boundary _ _ i,he,ite_eq_right hu]
  split <;> simp

def positive (f : Amount V) := univ.filter (fun a => 0 < f a)

/-- Remove the bottleneck amount. Every step except possibly the last
strictly decreases the number of positive arcs. -/
theorem Demand.peel (h : Demand f T v m) (hp : 0 < m) (hh : Inward f T v p) :
    ∃ a : ℚ, 0 < a ∧ a ≤ m ∧
      Demand (f - a • p.arcs) T v (m-a) ∧
      (a < m → positive (f - a • p.arcs) ⊂ positive f) := by
  have hl : p.label ∈ positive p.arcs :=
    mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le zero_lt_one p.used⟩
  obtain ⟨e,he,hmin⟩ := exists_min_image (positive p.arcs)
    (fun i => f i / p.arcs i) ⟨_,hl⟩
  have he' := (mem_filter.mp he).2
  let a := min m (f e / p.arcs e)
  have ha : 0 < a := lt_min hp (div_pos (hh.along he') he')
  have le : a ≤ m := min_le_left _ _
  refine ⟨a,ha,le,⟨?_,?_⟩,?_⟩
  · intro i
    change 0 ≤ f i - a * p.arcs i
    apply sub_nonneg.mpr
    rcases (p.nn i).eq_or_lt with hz | ht
    · rw [← hz,mul_zero]
      exact h.nn _
    exact (le_div_iff₀ ht).mp ((min_le_right _ _).trans
      (hmin i (mem_filter.mpr ⟨mem_univ _,ht⟩)))
  · intro i hi
    have eq : div (f - a • p.arcs) i = div f i - a * div p.arcs i := by
      simp only [div,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← mul_sum]
      ring
    rw [eq,h.net i hi,hh.net hi]
    split <;> ring
  · intro ht
    refine ⟨fun i hi => ?_,fun sub => ?_⟩
    · have hpos : 0 < f i - a * p.arcs i := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,hpos.trans_le
        (sub_le_self _ (mul_nonneg ha.le (p.nn _)))⟩
    · have hit : e ∈ positive f := mem_filter.mpr ⟨mem_univ _,hh.along he'⟩
      have hbad : 0 < f e - a * p.arcs e := (mem_filter.mp (sub hit)).2
      have eq : a = f e / p.arcs e := min_eq_right
        (le_of_not_gt fun hgt => ht.ne (min_eq_left hgt.le))
      rw [eq,div_mul_cancel₀ _ he'.ne',sub_self] at hbad
      exact (lt_irrefl _ hbad)

/-- Rational decomposition with a linear bound on the number of terms.
Any remaining internal circulation can be discarded. -/
theorem decompose (hv : v ∈ T) (h : Demand f T v m) (hp : 0 < m) :
    ∃ n : ℕ, ∃ (q : Fin n → Piece V) (w : Fin n → ℚ),
      n ≤ (positive f).card + 1 ∧
      (∀ i, 0 < w i ∧ Inward f T v (q i)) ∧ (∑ i, w i = m) ∧
      ∀ e, ∑ i, w i * (q i).arcs e ≤ f e := by
  suffices general : ∀ A : Finset (V × V), ∀ g : Amount V, ∀ b : ℚ,
      positive g = A → Demand g T v b → 0 < b →
      ∃ n : ℕ, ∃ (q : Fin n → Piece V) (w : Fin n → ℚ),
        n ≤ A.card + 1 ∧ (∀ i, 0 < w i ∧ Inward g T v (q i)) ∧
        (∑ i, w i = b) ∧ ∀ e, ∑ i, w i * (q i).arcs e ≤ g e from
    general _ _ _ rfl h hp
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro g b hs hg hb
    obtain ⟨p,hp',_⟩ := hg.path hv hb
    obtain ⟨a,ha,le,hd,sm⟩ := hg.peel hb hp'
    have cn (e) : 0 ≤ g e - a * p.arcs e := hd.nn e
    rcases le.eq_or_lt with he|ht
    · subst a
      refine ⟨1,fun _ => p,fun _ => b,by omega,fun _ => ⟨hb,hp'⟩,by simp,fun e => ?_⟩
      simpa using sub_nonneg.mp (cn e)
    have less : positive (g - a • p.arcs) ⊂ A := hs ▸ sm ht
    obtain ⟨n,q,w,sz,good,tot,cap⟩ := ih _ less _ _ rfl hd (sub_pos.mpr ht)
    refine ⟨n+1,Fin.cons p q,Fin.cons a w,?_,?_,?_,?_⟩
    · have lt := card_lt_card less
      omega
    · refine Fin.cases ⟨ha,hp'⟩ (fun i => ?_)
      exact ⟨(good i).1,(good i).2.mono fun e => sub_le_self _ (mul_nonneg ha.le (p.nn e))⟩
    · simp [Fin.sum_univ_succ,tot]
    · intro e
      simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
      have hle : ∑ i, w i * (q i).arcs e ≤ g e - a * p.arcs e := cap e
      linarith only [hle]

end ATSP.Local
