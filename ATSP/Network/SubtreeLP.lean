/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.LP.Laminar
public import ATSP.Network.Rank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Lattice

/-! # The cut improvement LP of Section 5

The variables are the lower amounts and a common lower bound for all the
upper cuts in the block. The feasible directions will preserve divergence
and every boundary value, including zero values. -/

@[expose] public section
namespace ATSP.Subtree
open Finset Matrix Prices

variable {V : Type*} [Fintype V] [DecidableEq V] {x φ y : Amount V} {T : Finset V}

abbrev Part (T : Finset V) := {D : Finset V // D.Nonempty ∧ D ⊆ T}

def inside (T : Finset V) (a : V × V) : Prop := a.1 ∈ T ∧ a.2 ∈ T

instance (T : Finset V) (a : V × V) : Decidable (inside T a) := by
  unfold inside
  infer_instance

structure Fixed (T : Finset V) (x φ y : Amount V) : Prop where
  lower : ∀ a, 0 ≤ y a
  upper : ∀ a, y a ≤ x a
  same : ∀ a, ¬ inside T a → y a = φ a
  balance : ∀ i, div y i = div φ i

def Good (T : Finset V) (x φ y : Amount V) (b : ℚ) : Prop :=
  Fixed T x φ y ∧ ∀ D : Part T, b ≤ incoming (x - y) D.val

theorem in_sub (x y : Amount V) (S : Finset V) :
    incoming (x - y) S = incoming x S - incoming y S := by
  simp only [incoming, Pi.sub_apply, sum_sub_distrib]

theorem Fixed.exit (h : Fixed T x φ y) : outgoing y T = outgoing φ T := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => h.same _ ?_
  exact fun hi => (mem_sdiff.mp hj).2 hi.2

private abbrev Col (V : Type*) := Option (V × V)
private abbrev Row (T : Finset V) :=
  (V × V) ⊕ (V × V) ⊕ V ⊕ V ⊕ Part T

private def vec (x : Amount V) (b : ℚ) : Col V → ℚ
  | none => b
  | some a => x a

private def mat (T : Finset V) : Matrix (Row T) (Col V) ℚ :=
  of <| Sum.elim (fun a => Pi.single (some a) (-1))
    (Sum.elim (fun a => Pi.single (some a) 1)
      (Sum.elim (fun i => vec (fun e => incidence e i) 0)
        (Sum.elim (fun i => vec (fun e => -incidence e i) 0)
          (fun D => vec (enters D.val) 1))))

private def rhs (T : Finset V) (x φ : Amount V) : Row T → ℚ :=
  Sum.elim (fun a => if inside T a then 0 else -φ a)
    (Sum.elim (fun a => if inside T a then x a else φ a)
      (Sum.elim (div φ)
        (Sum.elim (fun i => -div φ i) (fun D => incoming x D.val))))

private theorem spec (hφ : ∀ e, 0 ≤ φ e) (hφ' : ∀ e, φ e ≤ x e)
    (z : Col V → ℚ) : mat T *ᵥ z ≤ rhs T x φ ↔ Good T x φ (z ∘ some) (z none) := by
  let y := z ∘ some
  have ea (e : V × V) : (mat T *ᵥ z) (.inl e) = -y e := by
    change Pi.single (some e) (-1 : ℚ) ⬝ᵥ z = _
    rw [single_dotProduct, neg_one_mul]; rfl
  have eb (e : V × V) : (mat T *ᵥ z) (.inr (.inl e)) = y e := by
    change Pi.single (some e) (1 : ℚ) ⬝ᵥ z = _
    rw [single_dotProduct, one_mul]; rfl
  have ec (i : V) : (mat T *ᵥ z) (.inr (.inr (.inl i))) = div y i := by
    change vec (fun e => incidence e i) 0 ⬝ᵥ z = _
    rw [dotProduct_comm, dotProduct, Fintype.sum_option, ← div_eq]
    simp [vec, y]
  have ed (i : V) : (mat T *ᵥ z) (.inr (.inr (.inr (.inl i)))) = -div y i := by
    change vec (fun e => -incidence e i) 0 ⬝ᵥ z = _
    rw [dotProduct_comm, dotProduct, Fintype.sum_option, ← div_eq]
    simp [vec, y]
  have ee (D : Part T) : (mat T *ᵥ z) (.inr (.inr (.inr (.inr D)))) =
      z none + incoming y D.val := by
    change vec (enters D.val) 1 ⬝ᵥ z = _
    rw [dotProduct_comm, dotProduct, Fintype.sum_option, ← incoming_eq]
    simp [vec, y]
  constructor
  · intro h
    have low (e : V × V) : -y e ≤ if inside T e then 0 else -φ e :=
      (ea e).symm.trans_le (h _)
    have high (e : V × V) : y e ≤ if inside T e then x e else φ e :=
      (eb e).symm.trans_le (h _)
    have fixed (e : V × V) (he : ¬ inside T e) : y e = φ e := by
      have l := low e
      have u := high e
      rw [ite_eq_right he] at l u
      exact le_antisymm u (neg_le_neg_iff.mp l)
    refine ⟨⟨fun e => ?_,fun e => ?_,fixed,fun i => ?_⟩,fun D => ?_⟩
    · by_cases he : inside T e
      · simpa [he,y] using low e
      · exact (hφ e).trans_eq (fixed _ he).symm
    · by_cases he : inside T e
      · simpa [he,y] using high e
      · exact (fixed _ he).trans_le (hφ' e)
    · exact le_antisymm ((ec i).symm.trans_le (h _))
        (neg_le_neg_iff.mp ((ed i).symm.trans_le (h _)))
    · rw [in_sub, le_sub_iff_add_le]
      exact (ee D).symm.trans_le (h _)
  · rintro ⟨h,hb⟩ (e|e|i|i|D)
    · rw [ea]
      change -y e ≤ if inside T e then 0 else -φ e
      split
      · exact neg_nonpos.mpr (h.lower e)
      · next he => exact (congrArg Neg.neg (h.same _ he)).le
    · rw [eb]
      change y e ≤ if inside T e then x e else φ e
      split
      · exact h.upper e
      · next he => exact (h.same _ he).le
    · rw [ec]; exact (h.balance i).le
    · rw [ed]; exact (congrArg Neg.neg (h.balance i)).le
    · rw [ee]
      exact le_sub_iff_add_le.mp ((hb D).trans_eq (in_sub _ _ _))


def tight (T : Finset V) (x y : Amount V) (b : ℚ) : Finset (Part T) :=
  univ.filter fun D => incoming (x - y) D.val = b

theorem mem_tight {b : ℚ} {D : Part T} :
    D ∈ tight T x y b ↔ incoming (x - y) D.val = b := by simp [tight]

/-- First maximize the least entering upper amount. Among all maximizers take
one with fewest tight cuts. No relative interior theorem is required. -/
theorem best (ht : T.Nonempty) (hφ : ∀ a, 0 ≤ φ a) (hu : ∀ a, φ a ≤ x a) :
    ∃ (y : Amount V) (b : ℚ), Good T x φ y b ∧ (tight T x y b).Nonempty ∧
      ∀ y', Good T x φ y' b → ¬tight T x y' b ⊂ tight T x y b := by
  classical
  let c : Col V → ℚ := Pi.single none 1
  have obj (z : Col V → ℚ) : c ⬝ᵥ z = z none := by simp [c]
  have feas : ∃ z, mat T *ᵥ z ≤ rhs T x φ := by
    refine ⟨vec φ 0, (spec hφ hu _).mpr ⟨⟨hφ,hu,fun _ _ => rfl,fun _ => rfl⟩,fun D => ?_⟩⟩
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sub_nonneg.mpr (hu _)
  have bd : BddAbove ((c ⬝ᵥ ·) '' {z | mat T *ᵥ z ≤ rhs T x φ}) := by
    refine ⟨incoming x T, Set.forall_mem_image.mpr fun z hz => ?_⟩
    have H := (spec hφ hu z).mp hz
    rw [obj]
    refine (H.2 ⟨T,ht,Subset.rfl⟩).trans ?_
    rw [in_sub]
    exact sub_le_self _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => H.1.lower _)
  obtain ⟨z,hz,hmax⟩ := Matrix.exists_isGreatest_of_bddAbove (mat T) (rhs T x φ) c feas bd
  let b := z none
  let P (n : ℕ) := ∃ y, Good T x φ y b ∧ (tight T x y b).card = n
  have ex : ∃ n, P n := ⟨_,_,(spec hφ hu z).mp hz,rfl⟩
  obtain ⟨y,hy,eq⟩ := Nat.find_spec ex
  refine ⟨y,b,hy,?_,fun u h' hsub => ?_⟩
  · have : Nonempty (Part T) := ⟨⟨T,ht,Subset.rfl⟩⟩
    obtain ⟨D,hD⟩ := Finite.exists_min (fun D : Part T => incoming (x-y) D.val)
    let w := vec y (incoming (x-y) D.val)
    have hw : mat T *ᵥ w ≤ rhs T x φ := (spec hφ hu _).mpr ⟨hy.1, hD⟩
    have he := hmax.2 (show c ⬝ᵥ w ∈ (c ⬝ᵥ ·) '' {v | mat T *ᵥ v ≤ rhs T x φ}
      from ⟨w,hw,rfl⟩)
    rw [obj,obj] at he
    exact ⟨D,mem_tight.mpr (le_antisymm he (hy.2 D))⟩
  · have min := Nat.find_min' ex (show P (tight T x u b).card from ⟨u,h',rfl⟩)
    rw [← eq] at min
    exact (card_lt_card hsub).not_ge min


private theorem step {I : Type*} [Finite I] [Nonempty I] (v d : I → ℚ)
    (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, v i = 0 → 0 ≤ d i) :
    ∃ t : ℚ, 0 < t ∧ ∀ i, 0 ≤ v i + t * d i ∧ (v i + t * d i = 0 → v i = 0 ∧ d i = 0) := by
  let bound (i : I) := if d i < 0 then v i / -d i else 1
  have pos (i : I) : 0 < bound i := by
    unfold bound
    split
    · next h =>
      exact div_pos ((hv i).lt_of_ne (fun he => h.not_ge (hd i he.symm))) (neg_pos.mpr h)
    · exact zero_lt_one
  obtain ⟨k,hk⟩ := Finite.exists_min bound
  let t := bound k / 2
  have ht : 0 < t := half_pos (pos k)
  refine ⟨t,ht,fun i => ?_⟩
  rcases lt_or_ge (d i) 0 with h|h
  · have hh := lt_of_lt_of_le (half_lt_self (pos k)) (hk i)
    unfold bound at hh
    rw [ite_eq_left h, lt_div_iff₀ (neg_pos.mpr h)] at hh
    have H : 0 < v i + t * d i := by unfold t; unfold bound; linarith
    exact ⟨H.le,fun h => (H.ne' h).elim⟩
  · have hp := mul_nonneg ht.le h
    refine ⟨add_nonneg (hv i) hp,fun h₀ => ⟨by linarith [hv i],?_⟩⟩
    exact (mul_eq_zero.mp (show t * d i = 0 by linarith [hv i])).resolve_left ht.ne'

/-- Perturb the lower flow in direction -w. No slack cut becomes tight. -/
theorem improve {b : ℚ} (h : Good T x φ y b) (D : Part T) (hD : D ∈ tight T x y b)
    (w : Amount V) (out : ∀ e, ¬ inside T e → w e = 0) (bal : ∀ i, div w i = 0)
    (lo : ∀ e, y e = 0 → w e ≤ 0) (hi : ∀ e, y e = x e → 0 ≤ w e)
    (inc : ∀ F ∈ tight T x y b, 0 ≤ incoming w F.val) (pos : 0 < incoming w D.val) :
    ∃ u, Good T x φ u b ∧ tight T x u b ⊂ tight T x y b := by
  let I := (V × V) ⊕ (V × V) ⊕ Part T
  have : Nonempty I := ⟨.inr (.inr D)⟩
  let v : I → ℚ := Sum.elim y (Sum.elim (x-y) (fun F => incoming (x-y) F.val - b))
  let d : I → ℚ := Sum.elim (-w) (Sum.elim w (fun F => incoming w F.val))
  have hv : ∀ i, 0 ≤ v i := by
    rintro (e|e|F)
    · exact h.1.lower e
    · exact sub_nonneg.mpr (h.1.upper e)
    · exact sub_nonneg.mpr (h.2 F)
  have hd : ∀ i, v i = 0 → 0 ≤ d i := by
    rintro (e|e|F) he
    · exact neg_nonneg.mpr (lo _ he)
    · exact hi e (sub_eq_zero.mp he).symm
    · exact inc F (mem_tight.mpr (sub_eq_zero.mp he))
  obtain ⟨t,_,ht⟩ := step v d hv hd
  let u := y - t • w
  have eq (F : Part T) :
      incoming (x-u) F.val - b = v (.inr (.inr F)) + t * d (.inr (.inr F)) := by
    change incoming (x - (y - t • w)) _ - b = incoming (x-y) _ - b + t * incoming w _
    simp only [incoming, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, mul_sum]
    ring
  refine ⟨u, ⟨⟨fun e => ?_,fun e => ?_,fun e he => ?_,fun i => ?_⟩,fun F => ?_⟩, ?_, ?_⟩
  · have hh : 0 ≤ y e + t * -w e := (ht (.inl e)).1
    simpa [sub_eq_add_neg, u] using hh
  · have hh : 0 ≤ x e - y e + t * w e := (ht (.inr (.inl e))).1
    change y e - t * w e ≤ x e
    linarith
  · simp [u,out _ he,h.1.same _ he]
  · have hb := bal i
    have hf := h.1.balance i
    simp only [u,div,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← mul_sum] at *
    linear_combination hf - t * hb
  · rw [← sub_nonneg,eq]
    exact (ht _).1
  · intro F hF
    have hf := (ht (.inr (.inr F))).2 ((eq F).symm.trans (sub_eq_zero.mpr (mem_tight.mp hF)))
    exact mem_tight.mpr (sub_eq_zero.mp hf.1)
  · intro h'
    have hh := (ht (.inr (.inr D))).2
      ((eq D).symm.trans (sub_eq_zero.mpr (mem_tight.mp (h' hD))))
    exact pos.ne' hh.2

end ATSP.Subtree
