/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scale.Raw
public import ATSP.Certificate.Tour.ScaleData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The trimmed scale distribution of Sections 6 and 7

We retain a common finite list for all tests. The untrimmed law is present
only in the proof. Trimming is exact on every initial interval and changes
the optional load at any threshold by at most 10⁻⁸.
-/

@[expose] public section
noncomputable section
namespace ATSP.Scale

open ATSP.Certificate.Tour.Scales

def eps : ℝ := 1/100000000
def allowance : ℝ := 717/200
def eta : ℝ := allowance - 3

def meanBound (ws : List Row) : ℝ := lastWeight 0 ws * stop 2 ws

/-- Selection of the private passages is strict. -/
def lowProb (μ : Law) (e : ℝ) : ℝ :=
  avg μ (fun s => if s*e < 1 then 1 else 0)

def lowLoad (μ : Law) (d e : ℝ) : ℝ :=
  avg μ (fun s => if s*e < 1 then s*d else 0)

def reference (ws : List Row) (w : Row) (d e : ℝ) : ℝ :=
  d * fraction w.l * min (1/e) (stop 2 ws)

theorem lowProb_eq (μ : Law) {e : ℝ} (he : 0 < e) : lowProb μ e = prob μ (1/e) := by
  unfold lowProb prob below
  exact avg_congr fun p _ => by simp only [lt_div_iff₀ he]

theorem lowLoad_eq (μ : Law) (d : ℝ) {e : ℝ} (he : 0 < e) :
    lowLoad μ d e = d * moment μ (1/e) := by
  unfold lowLoad moment below
  rw [← avg_mul]
  exact avg_congr fun p _ => by simp only [lt_div_iff₀ he,id_eq,ite_mul,zero_mul,mul_comm d]

/-- A common proof witness for all thresholds from both orientations. -/
structure Distribution (T : Finset ℝ) (ws : List Row) where
  untrimmed : Law
  final : Final untrimmed (stop 2 ws) (lastWeight 0 ws)
  head : ∃ w tail ζ, ws = w :: tail ∧ untrimmed = (2, fraction w.l) :: ζ ∧
    fraction w.l < 1 ∧ 4 - fraction w.l ≤ allowance
  cuts : ∀ r ∈ T, 2 < r → ∃ w, Band untrimmed r 2 ws w

theorem make (T : Finset ℝ) {ws : List Row} (valid : Valid 0 2 0 ws) (hne : ws ≠ [])
    (atom : ∀ w tail, ws = w :: tail → 4 - fraction w.l ≤ allowance) :
    Nonempty (Distribution T ws) := by
  obtain ⟨μ,h,hhead,ht⟩ := raw T valid hne
  refine ⟨⟨μ,h,?_,ht⟩⟩
  cases ws with
  | nil => contradiction
  | cons w tail =>
    obtain ⟨ζ,hζ,_⟩ := hhead w tail rfl
    rw [Valid] at valid
    exact ⟨w,tail,ζ,rfl,hζ,valid.2.2.1,atom w tail rfl⟩

/-- Specialization to the 279 kernel-verified certificate rows. -/
theorem certified (T : Finset ℝ) : Nonempty (Distribution T rows) :=
  make T rows_valid (fun h => by have he := rows_length; rw [h] at he; contradiction) first_atom

variable {T : Finset ℝ} {ws : List Row} {d e : ℝ}

namespace Distribution
variable (D : Distribution T ws)

def law : Law := clip D.untrimmed 1

theorem inside : Block D.law 2 3 :=
  (D.final.inside.clip_valid zero_le_one).widen le_rfl (D.final.scale.trans (by norm_num))

theorem total : mass D.law = 1 :=
  (D.final.inside.mass_clip zero_le_one).trans (min_eq_left D.final.enough)

theorem mean : first D.law ≤ meanBound ws := by
  have he := D.final.inside.avg_clip_le (f := id) (fun s hs _ => le_trans (by norm_num) hs) 1
  exact he.trans_eq D.final.value

include D in
theorem factor : meanBound ws + allowance + 4*eps < 5664071/1000000 := by
  unfold meanBound allowance eps
  linarith only [D.final.factor]

theorem mean_bound : first D.law ≤ 207907096/100000000 := by
  have he := D.factor
  unfold allowance eps at he
  linarith only [he,D.mean]

theorem small_scale : ∃ w tail ζ, ws = w :: tail ∧ D.law = (2, fraction w.l) :: ζ ∧
    4 - fraction w.l ≤ allowance := by
  obtain ⟨w,tail,ζ,hw,hμ,hl,ha⟩ := D.head
  refine ⟨w,tail,clip ζ (max 0 (1 - fraction w.l)),hw,?_,ha⟩
  rw [law,hμ,clip,min_eq_right hl.le]

theorem normalized (k : ℝ) : avg D.law (fun _ => k) = k := by
  rw [avg_const,D.total,mul_one]

theorem loss {f : ℝ → ℝ} (h : ∀ s, 2 ≤ s → s < 3 → f s ≤ 1) :
    avg D.untrimmed f - avg D.law f ≤ eps := by
  have he := (D.final.inside.widen le_rfl (by linarith [D.final.scale] : stop 2 ws ≤ 3)).clip_loss h 1
  exact he.trans (by rw [show mass (clip D.untrimmed 1) = 1 from D.total]
                     unfold eps
                     linarith only [D.final.excess])

theorem load_bounds (hd : 0 ≤ d) (hde : d ≤ e) :
    0 ≤ lowLoad D.law d e ∧ lowLoad D.law d e ≤ lowLoad D.law e e ∧
      lowLoad D.law e e ≤ lowProb D.law e ∧ lowProb D.law e ≤ 1 := by
  unfold lowLoad lowProb
  refine ⟨D.inside.avg_nonneg ?_,D.inside.avg_mono ?_,D.inside.avg_mono ?_,?_⟩
  · intro s hs _
    split
    · exact mul_nonneg (by linarith) hd
    · exact le_rfl
  · intro s hs _
    split
    · exact mul_le_mul_of_nonneg_left hde (by linarith)
    · exact le_rfl
  · intro s _ _
    split
    · exact le_of_lt ‹_›
    · exact le_rfl
  · refine (D.inside.avg_mono (g := fun _ => 1) ?_).trans_eq (D.normalized _)
    intro s _ _
    split <;> simp

/-- The selected row satisfies every bound of equation (9), including for
thresholds beyond the support or exactly on a jump. -/
theorem threshold (hd : 0 ≤ d) (hde : d ≤ e) (he : 0 < e) (hhalf : e < 1/2)
    (ht : 1/e ∈ T) :
    ∃ w, Selected (1/e) 2 ws w ∧
      fraction w.l ≤ fraction w.a ∧
      fraction w.a ≤ lowProb D.law e ∧ lowProb D.law e ≤ fraction w.b ∧
      e ≤ fraction w.e ∧ fraction w.e ≤ 1/2 ∧
      reference ws w d e - eps ≤ lowLoad D.law d e ∧
      lowLoad D.law d e ≤ reference ws w d e ∧ reference ws w d e ≤ fraction w.l := by
  have hr : 2 < 1/e := (lt_div_iff₀ he).mpr (by linarith)
  obtain ⟨w,h⟩ := D.cuts _ ht hr
  have hp : lowProb D.law e = min 1 (prob D.untrimmed (1/e)) :=
    (lowProb_eq _ he).trans (D.final.inside.prob_clip zero_le_one _)
  have heq : lowLoad D.untrimmed d e = reference ws w d e := by
    rw [lowLoad_eq _ d he, h.exactMoment, reference,mul_assoc]
  have low : lowLoad D.untrimmed d e - lowLoad D.law d e ≤ eps := by
    unfold lowLoad
    apply D.loss
    intro s hs _
    split
    · exact (mul_le_mul_of_nonneg_left hde (by linarith : 0 ≤ s)).trans (le_of_lt ‹_›)
    · exact zero_le_one
  have up : lowLoad D.law d e ≤ lowLoad D.untrimmed d e := by
    unfold lowLoad
    apply D.final.inside.avg_clip_le
    intro s hs _
    split
    · exact mul_nonneg (by linarith) hd
    · exact le_rfl
  refine ⟨w,h.row,h.leAlpha,h.lower.trans_eq hp.symm,hp.le.trans h.upper,?_,h.half,
    ?_,up.trans_eq heq,?_⟩
  · simpa only [one_div, inv_inv] using h.level
  · rw [← heq]
    linarith only [low]
  · have hL := h.positive.le
    rw [reference, mul_comm d, mul_assoc]
    apply mul_le_of_le_one_right hL
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hd)
    rwa [← mul_div_assoc, mul_one, div_le_one he]

theorem small_load {w : Row} (hr : lowLoad D.law d e ≤ reference ws w d e)
    (hs : reference ws w d e ≤ eta + eps) {A : ℝ} (ha : 1 ≤ A) :
    3*A + lowLoad D.law d e ≤ (allowance + eps)*A := by
  unfold eta allowance eps at *
  linarith

theorem large_load {w : Row} (hr : reference ws w d e - eps ≤ lowLoad D.law d e)
    (hs : eta + eps < reference ws w d e) : eta < lowLoad D.law d e := by
  linarith

end Distribution
end ATSP.Scale
