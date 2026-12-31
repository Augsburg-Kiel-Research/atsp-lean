/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Failure
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Local capacities and maximizing selections

Labels need not be distinct vertices. The same label can carry upper
and lower mass. The construction also works for a single label per
location after combining capacities at that location.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Table

open ATSP.Scale.Ports Finset

structure Labels (I V : Type*) [Fintype I] (s : Scales.Row) where
  loc : I → V
  up : I → ℚ
  lo : I → ℚ
  up_nn : ∀ i, 0 ≤ up i
  lo_nn : ∀ i, 0 ≤ lo i
  unit : 1 ≤ ∑ i, (up i + lo i)
  large : 27/100 ≤ ∑ i, lo i
  small : ∑ i, lo i ≤ rate s.e

variable {I V : Type*} [Fintype I] {s : Scales.Row}

namespace Labels

variable (L : Labels I V s)

def total (i : I) := L.up i + L.lo i
def mass := ∑ i, L.lo i
def lower : I → ℚ := normalize L.lo L.mass

theorem mass_pos : 0 < L.mass := (by norm_num : (0:ℚ) < 27/100).trans_le L.large

theorem lower_law : Probability L.lower :=
  normalize_probability L.lo_nn L.mass_pos rfl

theorem total_nn (i : I) : 0 ≤ L.total i := add_nonneg (L.up_nn _) (L.lo_nn _)

theorem upper_mass (hs : Bounds s) : 1/2 ≤ ∑ i, L.up i := by
  have hh := L.unit
  rw [sum_add_distrib] at hh
  linarith only [hh,L.small,hs.half]

def arm (f : V → ℚ) (i : I) := f (L.loc i)
def lowGain (f : V → ℚ) := avg L.lower (L.arm f)

theorem law (f : V → ℚ) : gain (L.arm f) L.lo = L.mass * L.lowGain f := by
  unfold gain lowGain avg
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,lower,normalize_eq _ L.mass_pos.ne',mul_comm]

theorem low_range {f : V → ℚ} (h : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    0 ≤ L.lowGain f ∧ L.lowGain f ≤ 1 :=
  avg_range L.lower_law (fun _ => h _)

def highGain (f : V → ℚ) (z : I → ℚ) := 2 * gain (L.arm f) z

theorem high_eq (f : V → ℚ) (z : I → ℚ) :
    avg (fun i => 2 * z i) (L.arm f) = L.highGain f z := by
  unfold avg highGain gain
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc,mul_comm (z i)]

theorem high_range {f : V → ℚ} (h : ∀ v, 0 ≤ f v ∧ f v ≤ 1)
    {z : I → ℚ} (hz : Selection L.up (1/2) z) :
    0 ≤ L.highGain f z ∧ L.highGain f z ≤ 1 := by
  rw [← high_eq]
  exact avg_range hz.double.1 (fun _ => h _)

structure Optimum (f : V → ℚ) where
  whole : I → ℚ
  half : I → ℚ
  r : ℚ
  best : Best L.total (L.arm f) 1 whole
  top : Half L.up (L.arm f) half r

theorem optimum_exists (hs : Bounds s) (f : V → ℚ) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    Nonempty (L.Optimum f) := by
  obtain ⟨z,hz,_⟩ := exists_best L.total (L.arm f) L.total_nn zero_lt_one L.unit
  obtain ⟨w,r,hw⟩ := half_exists L.up_nn (fun i => hf (L.loc i)) (L.upper_mass hs)
  exact ⟨z,w,r,hz,hw⟩

namespace Optimum

variable {L} {f : V → ℚ} (A : L.Optimum f)

def F := gain (L.arm f) A.whole
def P := L.highGain f A.half
def H := L.lowGain f * (1-A.r)

theorem F_range (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) : 0 ≤ A.F ∧ A.F ≤ 1 := by
  have hw : Probability A.whole := ⟨fun i => (A.best.range i).1,A.best.mass⟩
  have he : A.F = avg A.whole (L.arm f) :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  exact avg_range hw fun _ => hf _

theorem P_range (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) : 0 ≤ A.P ∧ A.P ≤ 1 :=
  L.high_range hf A.top.toSelection

theorem H_range (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) : 0 ≤ A.H ∧ A.H ≤ 1 := by
  obtain ⟨hl,hu⟩ := L.low_range hf
  exact ⟨mul_nonneg hl (sub_nonneg.mpr A.top.range_r.2),
    (mul_le_of_le_one_right hl (sub_le_self _ A.top.range_r.1)).trans hu⟩

theorem dominates {z : I → ℚ} (hz : Selection L.up (1/2) z) : L.highGain f z ≤ A.P :=
  mul_le_mul_of_nonneg_left (A.top.optimal z hz) (by norm_num)

theorem threshold (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    AtThreshold (rate s.e) A.F A.P (L.lowGain f) A.H A.r :=
  threshold_of_best A.top (fun _ => hf _) L.lo_nn A.best (L.law f)
    (L.low_range hf).1 L.small

theorem rows (hs : Bounds s) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    A.H ≤ L.lowGain f ∧ A.F ≤ A.P + rate s.e * A.H ∧
    A.P/2 + 27/100 * L.lowGain f ≤ A.F :=
  (A.top.single_rows (fun _ => hf _) L.lo_nn A.best (L.small.trans hs.half) (L.law f)
    (L.low_range hf).1 L.large L.small).2

end Optimum
end Labels

/-- Farthest-neighbour data for directed distances scaled to at most one. -/
structure Geometry (V : Type*) where
  length : V → V → ℚ
  range : ∀ i j, 0 ≤ length i j ∧ length i j ≤ 1
  pred : V → V
  succ : V → V
  incoming : ∀ i v, length i v ≤ length (pred v) v
  outgoing : ∀ i v, length v i ≤ length v (succ v)

namespace Geometry

theorem exists_of_normalized [Fintype V] [Nonempty V] (d : V → V → ℚ)
    (hd : ∀ i j, 0 ≤ d i j ∧ d i j ≤ 1) : ∃ G : Geometry V, G.length = d := by
  have hh (f : V → ℚ) : ∃ i, ∀ j, f j ≤ f i := by
    obtain ⟨i,_,h⟩ := exists_max_image univ f univ_nonempty
    exact ⟨i,fun j => h j (mem_univ _)⟩
  choose i hi using fun v => hh (fun x => d x v)
  choose j hj using fun v => hh (d v)
  exact ⟨⟨d,hd,i,j,fun a b => hi b a,fun a b => hj b a⟩,rfl⟩

variable (G : Geometry V)

def inMax (v : V) := G.length (G.pred v) v
def outMax (v : V) := G.length v (G.succ v)
def r (v x : V) := G.inMax v - G.length x v
def t (v x : V) := G.outMax v - G.length v x

theorem r_range (v x : V) : 0 ≤ G.r v x ∧ G.r v x ≤ 1 :=
  ⟨sub_nonneg.mpr (G.incoming _ _),(sub_le_self _ (G.range _ _).1).trans (G.range _ _).2⟩

theorem t_range (v x : V) : 0 ≤ G.t v x ∧ G.t v x ≤ 1 :=
  ⟨sub_nonneg.mpr (G.outgoing _ _),(sub_le_self _ (G.range _ _).1).trans (G.range _ _).2⟩

end Geometry
end ATSP.Certificate.Tour.Table
