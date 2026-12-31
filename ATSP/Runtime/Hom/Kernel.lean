/-
SPDX-License-Identifier: Apache-2.0
Adapted from Alimi-Moemke-Research/wtap-lean, commit
6df0fc79ac653f3561065491e1ebe4af4421e2c4, Uniform/Frontier.
The ATSP project extracts the general solver, groups related modules,
and removes application-specific interfaces and diagnostic commands.
See THIRD_PARTY.md for the source mapping and contributors.
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
public import CslibFrontier.Foundations.Data.List.Lookup
public import CslibFrontier.Foundations.Data.Nat.BinarySize
public import CslibFrontier.Tactic.PolyTime
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Tauto

@[expose] public section

/- Shared encoding and list lemmas -/
namespace WTAP
open Finset
open scoped Classical

abbrev Time.Tape := List Bool

noncomputable def BinarySystem.pos {I : Type} [Fintype I] (x : I → ℝ) : Finset I :=
  univ.filter (fun i => 0 < x i)

def Time.Schedule.System.cast {I : Type} (q : I → ℚ) (i : I) := (q i : ℝ)

namespace Frontier
open Time Turing.MultiTapeTM ComputableInPolyTime

namespace Compress
abbrev keyEnc := encList encBool
abbrev keysEnc := encList keyEnc
end Compress

namespace Codec
theorem tabulate {α : Type} {n : ℕ} {f : ℕ → α} {g : Fin n → α}
    (h : ∀ i, f i.val = g i) : (List.range n).map f = List.ofFn g := by
  apply List.ext_getElem
  · simp
  · intro j hj _
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact h ⟨j,by simpa using hj⟩
end Codec

namespace Raw
theorem tab_get {α : Type} {n : ℕ} (f : Fin n → α) (d : α) (i : Fin n) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
end Raw

namespace Trimming
theorem maximum_time : ComputableInPolyTime (fun xs : List ℕ => xs.foldl max 0)
    (encList encNat) encNat := by
  have a := (fst (encProd (encList encNat) encNat) encNat).snd'
  have b := snd (encProd (encList encNat) encNat) encNat
  refine foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat)
    (encB := encNat) (par := fun xs : List ℕ => xs) (list := fun xs => xs)
    (step := fun _ => max) id' id' (const 0) ?_
    (growth := fun xs => (encList encNat xs).length) .self ?_
  · apply ((binary_le' a b).ite b a).of_enc_eq
    intro z
    simp [max_def]
  · intro xs acc y mem
    have h := length_le_encList_of_mem encNat mem
    rcases le_total acc y with hle|hle
    · rw [max_eq_right hle]
      omega
    · rw [max_eq_left hle]
      omega
end Trimming

namespace ScheduleData
def both {α β : Type} (xs : List α) (ys : List β) := xs.map Sum.inl ++ ys.map Sum.inr

theorem enumerate_both {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) (mx : ∀ a, a ∈ xs) (my : ∀ b, b ∈ ys) :
    (both xs ys).Nodup ∧ ∀ z, z ∈ both xs ys := by
  constructor
  · rw [both,List.nodup_append]
    refine ⟨hx.map (fun _ _ => Sum.inl.inj),hy.map (fun _ _ => Sum.inr.inj),?_⟩
    rintro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    simp
  · rintro (a|b) <;> simp [both,mx,my]
end ScheduleData

namespace Decision
noncomputable def enumeration {I : Type} (xs : List I) (hn : xs.Nodup) (hc : ∀ i, i ∈ xs) :
    Fin xs.length ≃ I :=
  Equiv.ofBijective xs.get ⟨List.nodup_iff_injective_get.mp hn,
    fun i => List.mem_iff_get.mp (hc i)⟩
end Decision

namespace Prune
open Compress
def diagonal (n : ℕ) (mask : Tape) :=
  (List.range n).map fun i =>
    (List.range n).map fun j => decide (i = j) && mask.getD i false
variable {I J : Type} (cols : List I) (rows : List J)
abbrev colsRows (rs : List J) (cs : List I) := ScheduleData.both rs cs

theorem colsRows_enum (hc : cols.Nodup) (mc : ∀ i, i ∈ cols)
    (hr : rows.Nodup) (mr : ∀ j, j ∈ rows) :
    (colsRows rows cols).Nodup ∧ ∀ a, a ∈ colsRows rows cols :=
  ScheduleData.enumerate_both hr hc mr mc

variable [DecidableEq I]

def disabled (S : Finset I) := cols.map fun i => decide (i ∉ S)

theorem disabled_all [Fintype I] :
    disabled cols Finset.univ = List.replicate cols.length false := by
  simp [disabled,List.map_const']

theorem disabled_set (hc : cols.Nodup) (S : Finset I) (i : Fin cols.length) :
    (disabled cols S).set i.val true = disabled cols (S.erase (cols.get i)) := by
  apply List.ext_getElem (by simp [disabled])
  intro j hj _
  have hj' : j < cols.length := by simpa [disabled] using hj
  have he : cols[j] = cols[i.val] ↔ i.val = j := by
    change cols.get ⟨j,hj'⟩ = cols.get i ↔ _
    rw [(List.nodup_iff_injective_get.mp hc).eq_iff, Fin.ext_iff, eq_comm]
  rw [List.getElem_set]
  by_cases h : i.val = j <;> simp [h,disabled,Finset.mem_erase,he]

omit [DecidableEq I] in
abbrev stateEnc := encProd encUnary keyEnc

theorem diagonal_time :
    ComputableInPolyTime (fun z : ℕ × Tape => diagonal z.1 z.2) stateEnc keysEnc := by
  have n := fst encUnary keyEnc
  have p := fst stateEnc encUnary
  have i := snd stateEnc encUnary
  have b := listGetDWithInput p.snd' i false
  have x := fst (encProd stateEnc encUnary) encUnary
  have eq := x.snd'.decide_eq' (snd _ _)
  exact listTabulate (g := fun (z : ℕ × Tape) i => (List.range z.1).map fun j =>
    decide (i = j) && z.2.getD i false) n
    (listTabulate (g := fun (z : (ℕ × Tape) × ℕ) j => decide (z.2 = j) && z.1.2.getD z.2 false)
      p.fst' (bool_and.comp (eq.prod (b.comp x))))
end Prune

end Frontier
end WTAP

/- AlternativeMatrix.lean -/
namespace WTAP.Time.Alternative
open Finset

section General
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- A nonzero nonnegative vector in the left kernel. -/
def Witness (M : X → Y → ℤ) (x : X → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∃ i, 0 < x i) ∧
  ∀ j, ∑ i, (M i j : ℝ) * x i = 0

theorem excludes (M : X → Y → ℤ) (v : Y → ℝ)
    (hv : ∀ i, 0 < ∑ j, (M i j : ℝ) * v j) :
    ¬ ∃ x, Witness M x := by
  rintro ⟨x,hn,⟨a,ha⟩,hz⟩
  have hp : 0 < ∑ i, (∑ j, (M i j : ℝ) * v j) * x i :=
    sum_pos' (fun i _ => mul_nonneg (hv i).le (hn i))
      ⟨a,mem_univ _,mul_pos (hv a) ha⟩
  have h (i : X) (j : Y) : (M i j : ℝ) * v j * x i = (M i j : ℝ) * x i * v j :=
    mul_right_comm _ _ _
  simp only [sum_mul,h] at hp
  rw [sum_comm] at hp
  simp only [← sum_mul,hz,zero_mul,sum_const_zero,lt_self_iff_false] at hp

omit [Fintype Y] in
theorem witness_of_hull (M : X → Y → ℤ)
    (hh : (0 : Y → ℝ) ∈ convexHull ℝ (Set.range (fun i j => (M i j : ℝ)))) :
    ∃ x, Witness M x := by
  classical
  obtain ⟨K,fK,w,a,hn,hs,hr,he⟩ := mem_convexHull_iff_exists_fintype.mp hh
  choose π hπ using (show ∀ k, ∃ i, (fun j => (M i j : ℝ)) = a k from hr)
  let x (i : X) := ∑ k, if π k = i then w k else 0
  have hx (i : X) : 0 ≤ x i := sum_nonneg fun k _ => by split <;> simp [hn]
  have hsum : ∑ i, x i = 1 := by
    unfold x
    rw [sum_comm]
    simpa using hs
  refine ⟨x,hx,?_,fun j => ?_⟩
  · obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    exact ⟨i,lt_of_le_of_ne (hx i) hi.symm⟩
  · have hu := congrFun he j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hu
    unfold x
    simp only [mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq,mem_univ,ite_true]
    apply Eq.trans _ hu
    exact sum_congr rfl fun k _ => by rw [← hπ k,mul_comm]

/-- Finite-dimensional strict alternative by geometric separation. -/
theorem strict (M : X → Y → ℤ) (h : ¬ ∃ x, Witness M x) :
    ∃ v : Y → ℝ, ∀ i, 0 < ∑ j, (M i j : ℝ) * v j := by
  classical
  let z (i : X) (j : Y) := (M i j : ℝ)
  have hn : (0 : Y → ℝ) ∉ convexHull ℝ (Set.range z) :=
    fun ht => h (witness_of_hull M ht)
  obtain ⟨f,r,hr,hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((Set.finite_range z).isClosed_convexHull ℝ) hn
  rw [map_zero] at hr
  let e (j k : Y) : ℝ := if j = k then 1 else 0
  refine ⟨fun j => f (e j),fun i => ?_⟩
  have he : ∑ j, z i j • e j = z i := by
    ext j
    simp [e]
  have hfi := hr.trans (hf (z i) (subset_convexHull ℝ _ (Set.mem_range_self i)))
  have he' := congrArg f he
  rw [map_sum] at he'
  simp only [map_smul,smul_eq_mul,z] at he'
  exact hfi.trans_eq he'.symm
end General
end WTAP.Time.Alternative

/- AlternativeMargin.lean -/
/-!
# Quantitative separation without a determinant library

For signed integer equations Mx=0, x nonnegative with unit sum, keep a
designated coordinate strictly positive during support reduction. At
the end that coordinate is determined by the equations on the surviving
support. Compare componentwise fractional parts of integer multiples
of x. Their images under M (and their sums) are bounded integers, so
two images coincide. The difference of the two multipliers clears
the designated coordinate. This proof works also for singular M.
-/

namespace WTAP.Time.Alternative.Margin
open Finset
open scoped Classical
noncomputable section

variable {Γ Δ : Type} [Fintype Γ]
variable (M : Δ → Γ → ℤ) (a : Γ)

def lin (x : Γ → ℝ) (i : Δ) := ∑ j, (M i j : ℝ) * x j

def support (x : Γ → ℝ) := univ.filter (fun j => 0 < x j)

def Normal (x : Γ → ℝ) :=
  (∀ j, 0 ≤ x j) ∧ (∑ j, x j) = 1 ∧ (∀ i, lin M x i = 0) ∧ 0 < x a

def Locked (x : Γ → ℝ) :=
  ∀ g : Γ → ℝ, (∀ j, j ∉ support x → g j = 0) →
    ∑ j, g j = 0 → (∀ i, lin M g i = 0) → g a = 0

theorem lin_sub (x y : Γ → ℝ) (t : ℝ) (i : Δ) :
    lin M (fun j => x j - t * y j) i = lin M x i - t * lin M y i := by
  simp only [lin,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem lin_scale (x : Γ → ℝ) (c : ℝ) (i : Δ) :
    lin M (fun j => c * x j) i = c * lin M x i := by
  simp only [lin,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {M a} {x : Γ → ℝ}

/-- The sign is chosen so subtracting g increases the designated mass. -/
theorem direction (h : ¬ Locked M a x) :
    ∃ g : Γ → ℝ, (∀ j, j ∉ support x → g j = 0) ∧
      ∑ j, g j = 0 ∧ (∀ i, lin M g i = 0) ∧ g a < 0 := by
  unfold Locked at h
  push Not at h
  obtain ⟨g,hs,hg,hm,ha⟩ := h
  rcases lt_or_gt_of_ne ha with hn|hp
  · exact ⟨g,hs,hg,hm,hn⟩
  · exact ⟨fun j => (-1)*g j,fun j hj => by simp [hs j hj],
      by simp [hg],fun i => by rw [lin_scale,hm,mul_zero],by simp [hp]⟩

theorem shrink (hx : Normal M a x) (h : ¬ Locked M a x) :
    ∃ y : Γ → ℝ, Normal M a y ∧ support y ⊂ support x := by
  obtain ⟨g,hoff,hs,hm,ha⟩ := direction h
  have hp : (support g).Nonempty := by
    by_contra hneg
    have hu (j : Γ) : g j ≤ 0 := le_of_not_gt fun hpos =>
      hneg ⟨j,mem_filter.mpr ⟨mem_univ _,hpos⟩⟩
    have hlt : ∑ j, g j < 0 :=
      sum_neg' (fun j _ => hu j) ⟨a,mem_univ _,ha⟩
    exact hlt.ne hs
  obtain ⟨r,hr,hmin⟩ := (support g).exists_min_image (fun j => x j / g j) hp
  have hgr : 0 < g r := (mem_filter.mp hr).2
  have hxr : r ∈ support x := by
    by_contra hn
    exact hgr.ne' (hoff r hn)
  let t := x r / g r
  have ht : 0 ≤ t := div_nonneg (hx.1 r) hgr.le
  let y (j : Γ) := x j - t * g j
  have hsub : support y ⊆ support x := by
    intro j hj
    by_contra he
    apply he
    exact mem_filter.mpr ⟨mem_univ _,by simpa [y,hoff j he] using (mem_filter.mp hj).2⟩
  have hzero : y r = 0 := by unfold y t; rw [div_mul_cancel₀ _ hgr.ne',sub_self]
  refine ⟨y,⟨fun j => ?_,?_,fun i => ?_,?_⟩,
    (ssubset_iff_of_subset hsub).mpr ⟨r,hxr,fun hr => (mem_filter.mp hr).2.ne' hzero⟩⟩
  · apply sub_nonneg.mpr
    rcases le_or_gt (g j) 0 with hn|hp'
    · exact (mul_nonpos_of_nonneg_of_nonpos ht hn).trans (hx.1 j)
    · exact (le_div_iff₀ hp').mp (hmin j (mem_filter.mpr ⟨mem_univ _,hp'⟩))
  · simp only [y,sum_sub_distrib,← mul_sum,hs,hx.2.1,mul_zero,sub_zero]
  · unfold y
    rw [lin_sub,hm,hx.2.2.1,mul_zero,sub_zero]
  · exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ht ha.le) hx.2.2.2)

theorem lock (hx : Normal M a x) : ∃ y : Γ → ℝ, Normal M a y ∧ Locked M a y := by
  generalize he : (support x).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases h : Locked M a x
    · exact ⟨x,hx,h⟩
    obtain ⟨y,hy,hs⟩ := shrink hx h
    exact ih _ ((card_lt_card hs).trans_eq he) hy rfl

/-- Add the normalization as an extra row. -/
def aug (M : Δ → Γ → ℤ) : Option Δ → Γ → ℤ
  | none, _ => 1
  | some i, j => M i j

theorem normal_int (hx : Normal M a x) (i : Option Δ) :
    ∃ z : ℤ, lin (aug M) x i = z := by
  cases i with
  | none => exact ⟨1,by simp [lin,aug,hx.2.1]⟩
  | some i => exact ⟨0,by rw [Int.cast_zero]; exact hx.2.2.1 i⟩

def rem (x : Γ → ℝ) (m : ℕ) (j : Γ) := Int.fract ((m : ℝ) * x j)

theorem rem_int (hx : Normal M a x) (m : ℕ) (i : Option Δ) :
    ∃ z : ℤ, lin (aug M) (rem x m) i = z := by
  obtain ⟨z,hz⟩ := normal_int hx i
  let g (j : Γ) := ⌊(m:ℝ) * x j⌋
  have he : rem x m = fun j => (m:ℝ) * x j - 1 * (g j : ℝ) := by
    ext j
    rw [one_mul]
    rfl
  refine ⟨(m:ℤ)*z - ∑ j, aug M i j * g j,?_⟩
  rw [he,lin_sub,lin_scale,hz,one_mul]
  simp [lin]

def width (Γ : Type) [Fintype Γ] (B : ℕ) := B + Fintype.card Γ + 2

def exponent (Γ Δ : Type) [Fintype Γ] [Fintype Δ] (B : ℕ) :=
  (Fintype.card Δ + 1) * width Γ B

theorem rem_le {B : ℕ} (hm : ∀ i j, (M i j).natAbs ≤ 2^B)
    (x : Γ → ℝ) (m : ℕ) (i : Option Δ) :
    |lin (aug M) (rem x m) i| ≤ ((Fintype.card Γ * 2^B : ℕ) : ℝ) := by
  have h (j : Γ) : (aug M i j).natAbs ≤ 2^B := by
    cases i
    · exact Nat.one_le_pow _ _ (by decide)
    · exact hm _ _
  have bound (j : Γ) : |(aug M i j : ℝ) * rem x m j| ≤ ((2^B : ℕ) : ℝ) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ rem x m j from Int.fract_nonneg _)]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le).trans ?_
    have h₀ : |aug M i j| ≤ ((2^B:ℕ):ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h j
    exact_mod_cast h₀
  unfold lin
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s:=(univ : Finset Γ)) (fun j _ => bound j)

/-- Encode a signed residue image by translating its interval to the right. -/
theorem code {B : ℕ} (hm : ∀ i j, (M i j).natAbs ≤ 2^B)
    (hx : Normal M a x) (m : ℕ) (i : Option Δ) :
    ∃ c : Fin (2^width Γ B),
    lin (aug M) (rem x m) i + ((Fintype.card Γ * 2^B : ℕ) : ℝ) = (c.val : ℝ) := by
  let k := Fintype.card Γ * 2^B
  have hc : k < 2^(B + Fintype.card Γ) := by
    unfold k
    rw [add_comm,pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
  have hc' : k+k < 2^width Γ B := by rw [width,pow_add]; omega
  obtain ⟨z,hz⟩ := rem_int hx m i
  have hb : |(z:ℝ)| ≤ (k:ℝ) := by rw [← hz]; exact rem_le hm x m i
  have h : |z| ≤ (k:ℤ) := by exact_mod_cast hb
  obtain ⟨hl,hu⟩ := abs_le.mp h
  refine ⟨⟨(z + k).toNat,by omega⟩,?_⟩
  change _ + (k:ℝ) = (((z + k).toNat : ℕ):ℝ)
  conv_rhs => rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_add,Int.cast_natCast]
  rw [hz]

variable [Fintype Δ]

theorem collide {B : ℕ} (hm : ∀ i j, (M i j).natAbs ≤ 2^B)
    (hx : Normal M a x) :
    ∃ n m : ℕ, n < m ∧ m ≤ 2^exponent Γ Δ B ∧
      ∀ i, lin (aug M) (rem x m) i = lin (aug M) (rem x n) i := by
  choose C hC using code hm hx
  let N := 2^exponent Γ Δ B
  have hc : Fintype.card (Option Δ → Fin (2^width Γ B)) < Fintype.card (Fin (N+1)) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_option,← pow_mul,
      mul_comm (width Γ B)]
    exact Nat.lt_succ_self _
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun p : Fin (N+1) => C p.val) hc
  have pair : ∃ n m : ℕ, n < m ∧ m ≤ N ∧ C n = C m := by
    rcases lt_or_gt_of_ne huv with h|h
    · exact ⟨u.val,v.val,h,Nat.le_of_lt_succ v.isLt,he⟩
    · exact ⟨v.val,u.val,h,Nat.le_of_lt_succ u.isLt,he.symm⟩
  obtain ⟨n,m,hlt,hb,he⟩ := pair
  refine ⟨n,m,hlt,hb,fun i => ?_⟩
  apply add_right_cancel (b:=((Fintype.card Γ * 2^B : ℕ) : ℝ))
  rw [hC,hC,he]

/-- At a locked point the same residue code forces the designated
coordinate to have a small denominator. -/
theorem margin_locked {B : ℕ} (hm : ∀ i j, (M i j).natAbs ≤ 2^B)
    (hx : Normal M a x) (hu : Locked M a x) :
    1 ≤ (2:ℝ)^exponent Γ Δ B * x a := by
  obtain ⟨n,m,hlt,hb,he⟩ := collide hm hx
  let g (j : Γ) := rem x m j - 1 * rem x n j
  have hg (i : Option Δ) : lin (aug M) g i = 0 := by
    unfold g
    rw [lin_sub,he,one_mul,sub_self]
  have hs : ∑ j, g j = 0 := by simpa [lin,aug] using hg none
  have off (j : Γ) (hj : j ∉ support x) : g j = 0 := by
    have hz : x j = 0 := le_antisymm
      (le_of_not_gt (fun hp => hj (mem_filter.mpr ⟨mem_univ _,hp⟩))) (hx.1 j)
    simp [g,rem,hz]
  have ha := hu g off hs (fun i => hg (some i))
  unfold g rem Int.fract at ha
  let z := ⌊(m:ℝ) * x a⌋ - ⌊(n:ℝ) * x a⌋
  have hh : ((m-n:ℕ) : ℝ) * x a = (z:ℝ) := by
    unfold z
    rw [Nat.cast_sub hlt.le,Int.cast_sub]
    linarith only [ha]
  have hp : (0:ℤ) < z := by
    apply Int.cast_pos (R:=ℝ) |>.mp
    rw [← hh]
    exact mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)) hx.2.2.2
  have h1 : (1:ℝ) ≤ z := by exact_mod_cast (show (1:ℤ) ≤ z from hp)
  have hd : ((m-n:ℕ) : ℝ) ≤ (2:ℝ)^exponent Γ Δ B := by
    exact_mod_cast ((Nat.sub_le m n).trans hb)
  exact (h1.trans_eq hh.symm).trans (mul_le_mul_of_nonneg_right hd hx.2.2.2.le)

theorem margin {B : ℕ} (hm : ∀ i j, (M i j).natAbs ≤ 2^B)
    (hx : Normal M a x) :
    ∃ y : Γ → ℝ, Normal M a y ∧ 1 ≤ (2:ℝ)^exponent Γ Δ B * y a := by
  obtain ⟨y,hy,hr⟩ := lock hx
  exact ⟨y,hy,margin_locked hm hy hr⟩

end
end WTAP.Time.Alternative.Margin

/- Alternative.lean -/
/-!
# Polynomial-margin strict alternative for the schedule feasibility solver

All rows of the strict system, including dummy rows, have values between
one and an explicitly bounded power of two.  The normalization proof and
the fractional-part argument use real numbers only in the completeness
proof. The signed input matrix and the stopping budget are computable.
-/

namespace WTAP.Time.Alternative
open Finset
open scoped Classical
noncomputable section

namespace Margin
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Variables are the common lower bound, two nonnegative parts of a
dual vector, and one nonnegative slack per inequality. -/
abbrev Aux (X Y : Type) := Option ((Y ⊕ Y) ⊕ X)

def kernel (M : X → Y → ℤ) (i : X) : Aux X Y → ℤ
  | none => -1
  | some (.inl (.inl j)) => M i j
  | some (.inl (.inr j)) => -M i j
  | some (.inr k) => if i = k then -1 else 0

def decode (z : Aux X Y → ℝ) (j : Y) : ℝ :=
  z (some (.inl (.inl j))) - z (some (.inl (.inr j)))

omit [Fintype X] [Fintype Y] in
theorem kernel_bound {M : X → Y → ℤ} {B : ℕ} (hm : ∀ i j, (M i j).natAbs ≤ 2^B)
    (i : X) (j : Aux X Y) : (kernel M i j).natAbs ≤ 2^B := by
  have hh : 1 ≤ (2:ℕ)^B := Nat.one_le_pow _ _ (by decide)
  rcases j with _|((j|j)|k)
  · simpa [kernel] using hh
  · exact hm i j
  · simpa [kernel] using hm i j
  · by_cases h : i = k <;> simp [kernel,h,hh]

theorem expand (M : X → Y → ℤ) (z : Aux X Y → ℝ) (i : X) :
    lin (kernel M) z i =
    (∑ j, (M i j : ℝ) * decode z j) - z none - z (some (.inr i)) := by
  unfold lin
  rw [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [kernel,decode,mul_sub,sum_sub_distrib,Int.cast_neg,Int.cast_one,neg_mul,
    one_mul,sum_neg_distrib,Int.cast_ite,Int.cast_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,
    ite_true]
  ring

def initial (M : X → Y → ℤ) (v : Y → ℝ) (r : ℝ) : Aux X Y → ℝ
  | none => r
  | some (.inl (.inl j)) => max (v j) 0
  | some (.inl (.inr j)) => max (-v j) 0
  | some (.inr i) => (∑ j, (M i j : ℝ) * v j) - r

omit [Fintype X] in
theorem decode_initial (M : X → Y → ℤ) (v : Y → ℝ) (r : ℝ) :
    decode (initial M v r) = v := by
  ext j
  rcases le_total (v j) 0 with h|h
  · simp [decode,initial,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  · simp [decode,initial,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]

theorem normalize [Nonempty X] (M : X → Y → ℤ) (v : Y → ℝ)
    (hv : ∀ i, 0 < ∑ j, (M i j : ℝ) * v j) :
    ∃ z, Normal (kernel M) none z := by
  obtain ⟨i,_,hmin⟩ := univ.exists_min_image (fun i => ∑ j, (M i j : ℝ) * v j)
    univ_nonempty
  let r := ∑ j, (M i j : ℝ) * v j
  let z := initial M v r
  have hr : 0 < r := hv i
  have hz (a : Aux X Y) : 0 ≤ z a := by
    rcases a with _|((j|j)|k)
    · exact hr.le
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact sub_nonneg.mpr (hmin k (mem_univ _))
  have hk (j : X) : lin (kernel M) z j = 0 := by
    rw [expand]
    unfold z
    rw [decode_initial]
    exact sub_self _
  let D := ∑ j, z j
  have hd : 0 < D := sum_pos' (fun j _ => hz j) ⟨none,mem_univ _,hr⟩
  refine ⟨fun j => D⁻¹ * z j,fun j => mul_nonneg (inv_nonneg.mpr hd.le) (hz j),
    ?_,fun j => ?_,mul_pos (inv_pos.mpr hd) hr⟩
  · rw [← mul_sum]
    exact inv_mul_cancel₀ hd.ne'
  · rw [lin_scale,hk,mul_zero]

theorem quantitative [Nonempty X] {M : X → Y → ℤ} {B : ℕ}
    (hm : ∀ i j, (M i j).natAbs ≤ 2^B)
    (v : Y → ℝ) (hv : ∀ i, 0 < ∑ j, (M i j : ℝ) * v j) :
    ∃ u : Y → ℝ, ∀ i, 1 ≤ ∑ j, (M i j : ℝ) * u j ∧
      ∑ j, (M i j : ℝ) * u j ≤ (2:ℝ)^exponent (Aux X Y) X B := by
  obtain ⟨z,hz⟩ := normalize M v hv
  obtain ⟨y,hy,hpos⟩ := margin (kernel_bound hm) hz
  let D := (2:ℝ)^exponent (Aux X Y) X B
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨fun j => D * decode y j,fun i => ?_⟩
  have hi : ∑ j, (M i j : ℝ) * decode y j = y none + y (some (.inr i)) := by
    have hh := hy.2.2.1 i
    rw [expand] at hh
    linarith only [hh]
  have hsum : y none + y (some (.inr i)) ≤ 1 := by
    have hh := hy.2.1
    rw [Fintype.sum_option] at hh
    rw [← hh]
    exact add_le_add le_rfl (single_le_sum (f:=fun a => y (some a))
      (fun a _ => hy.1 _) (mem_univ _))
  have he : ∑ j, (M i j : ℝ) * (D * decode y j) = D * (y none + y (some (.inr i))) := by
    rw [← hi,mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [he]
  exact ⟨hpos.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hy.1 _)) hd),
    mul_le_of_le_one_right hd hsum⟩

end Margin
end
end WTAP.Time.Alternative

/- HomCore.lean -/
/-!
A homogeneous integer system. Each variable indexes one row of M,
and each equation indexes one column. The tape stores one vector per
equation, with the variable count explicit even when there are no equations.
-/
namespace WTAP.Frontier.Hom
open WTAP.Time Turing.MultiTapeTM

abbrev Data := ℕ × List (List ℤ)
abbrev dataEnc := encProd encUnary (encList (encList encIntBin))

variable {I J : Type}

def encode (cols : List I) (rows : List J) (M : I → J → ℤ) : Data :=
  (cols.length,rows.map fun j => cols.map fun i => M i j)

def Normal [Fintype I] (M : I → J → ℤ) (x : I → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∀ j, ∑ i, (M i j : ℝ) * x i = 0

def restrict [DecidableEq I] (M : I → J → ℤ) (S : Finset I) : I → J ⊕ I → ℤ :=
  fun i => Sum.elim (M i) (fun k => if i = k ∧ i ∉ S then 1 else 0)

def possible [Fintype I] (M : I → J → ℤ) (S : Finset I) :=
  ∃ x, Normal M x ∧ BinarySystem.pos x ⊆ S

def Decides (oracle : Data → Bool) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] (cols : List I) (rows : List J)
    (M : I → J → ℤ), cols.Nodup → (∀ i, i ∈ cols) →
      rows.Nodup → (∀ j, j ∈ rows) → (oracle (encode cols rows M) = true ↔ ∃ x, Normal M x)

end WTAP.Frontier.Hom

/- HomDecisionMath.lean -/
/-!
Normalize any nonzero nonnegative kernel vector to unit total mass.
The converse uses the unit equation to exclude the zero vector.
-/
namespace WTAP.Frontier.Hom
open WTAP.Time Finset

theorem normal_iff {I J : Type} [Fintype I] (M : I → J → ℤ) :
    (∃ x, Normal M x) ↔ ∃ x, Alternative.Witness M x := by
  constructor
  · rintro ⟨x,hn,hs,hk⟩
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
    exact ⟨x,hn,⟨i,lt_of_le_of_ne (hn i) hi.symm⟩,hk⟩
  · rintro ⟨x,hn,⟨i,hi⟩,hk⟩
    have hs : 0 < ∑ k, x k :=
      sum_pos' (fun k _ => hn k) ⟨i,mem_univ _,hi⟩
    refine ⟨fun k => x k * (∑ l, x l)⁻¹,fun k => mul_nonneg (hn k) (inv_nonneg.mpr hs.le),?_,?_⟩
    · rw [← sum_mul,mul_inv_cancel₀ hs.ne']
    · intro j
      simp only [← mul_assoc,← sum_mul,hk,zero_mul]

end WTAP.Frontier.Hom

/- HomPruneMath.lean -/
/-!
The extra diagonal rows are exactly the support restriction.
-/
namespace WTAP.Frontier.Hom
open WTAP.Time Finset
variable {I J : Type}

theorem restrict_iff [Fintype I] [DecidableEq I] {M : I → J → ℤ}
    {S : Finset I} {x : I → ℝ} :
    Normal (restrict M S) x ↔ Normal M x ∧ BinarySystem.pos x ⊆ S := by
  have diag (i : I) : (∑ k, (restrict M S k (.inr i) : ℝ) * x k) =
      if i ∉ S then x i else 0 := by
    rw [sum_eq_single i]
    · by_cases hi : i ∈ S <;> simp [restrict,hi]
    · intro k _ hki
      simp [restrict,hki]
    · simp
  constructor
  · intro h
    refine ⟨⟨h.1,h.2.1,fun j => h.2.2 (.inl j)⟩,?_⟩
    intro i hi
    by_contra hb
    have hh := h.2.2 (.inr i)
    rw [diag,ite_eq_left hb] at hh
    exact (mem_filter.mp hi).2.ne hh.symm
  · rintro ⟨h,hs⟩
    refine ⟨h.1,h.2.1,?_⟩
    rintro (j|i)
    · exact h.2.2 j
    rw [diag]
    split
    · next hn =>
      exact le_antisymm (le_of_not_gt fun hp => hn (hs (mem_filter.mpr ⟨mem_univ _,hp⟩))) (h.1 i)
    · rfl

end WTAP.Frontier.Hom
