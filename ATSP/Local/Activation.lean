/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Preserve
public import ATSP.Local.OrdinaryPrice
import Mathlib.Tactic.Linarith

/-! # The common threshold set and the stopping decisions

The orientation is true for the reversed lower flow. Zero exit mass
is always low, with no optional charge. A zero threshold never enters
the endpoint tests.
-/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank

variable {V : Type*} [DecidableEq V] [Fintype V] {B S : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {n : ℕ} {f : Fin n → Node x Y}
    (F : Control f S) (i : Fin n)

def lowerAt (o : Bool) : Amount V := if o then opposite x (F.lower i) else F.lower i
def input (o : Bool) := incoming (lowerAt F i o) (f i).zone
def exit (o : Bool) := outgoing (lowerAt F i o) (f i).zone

theorem counts (o : Bool) : 0 ≤ input F i o ∧ input F i o ≤ exit F i o := by
  cases o
  · exact F.mass i
  · have sp := (F.split (F.W i)).reversed F.feasible
    exact ⟨sum_nonneg fun _ _ => sum_nonneg fun _ _ => sp.nonneg _,
      sp.input_le_exit (active_subset (F.owner i))⟩

theorem one_high : 1/2 ≤ exit F i false ∨ 1/2 ≤ exit F i true :=
  (F.split (F.W i)).half_exit F.feasible (active_subset (F.owner i))
    (f i).block.inhabited (F.proper i)

def thresholds (F : Control f S) : Finset ℚ :=
  univ.image (fun a : Fin n × Bool => 1/exit F a.1 a.2)

theorem cut (o : Bool) : 1 / exit F i o ∈ thresholds F := mem_image.mpr ⟨(i,o),mem_univ _,rfl⟩

theorem test_count : (Scale.tests (thresholds F)).card ≤ 2 + 4*n := by
  have hc : (thresholds F).card ≤ n*2 := by
    refine card_image_le.trans_eq ?_
    simp
  have := Scale.tests_card (thresholds F)
  omega

instance (j : Fin n) : Decidable (F.Above j i) := by
  unfold Control.Above
  infer_instance

def enabled (P : Finset ℚ) (o : Bool) : Bool :=
  decide (∀ j, F.Above j i → ¬ lowAt (exit F j o) P)

theorem enabled_iff (σ : ℝ) (o : Bool) :
    enabled F i (Scale.pattern (thresholds F) σ) o = true ↔
      ∀ j, F.Above j i → 1 ≤ σ * (exit F j o : ℝ) := by
  simp only [enabled,decide_eq_true_eq]
  refine forall_congr' fun j => imp_congr_right fun _ => ?_
  have h := counts F j o
  rw [lowAt_iff (h.1.trans h.2) (cut F j o),not_lt]

theorem clear_enabled (hc : Clear F i) (σ : ℝ) (hs : 2 ≤ σ) (o : Bool) :
    enabled F i (Scale.pattern (thresholds F) σ) o = true := by
  rw [enabled_iff]
  intro j hj
  have half : 1/2 ≤ exit F j o := by
    cases o
    · exact (hc j hj).1
    · exact (hc j hj).2
  have he : (1:ℝ)/2 ≤ exit F j o := by simpa using (Rat.cast_le (K := ℝ)).mpr half
  linarith only [mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ exit F j o by linarith only [he]),he]

theorem disabled (o : Bool) (j : Fin n) (hj : F.Above j i) (lo : exit F j o < 1/2) :
    enabled F i (Scale.pattern (thresholds F) 2) o = false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,enabled_iff]
  have lt : (exit F j o:ℝ) < 1/2 := by simpa using (Rat.cast_lt (K := ℝ)).mpr lo
  intro h
  linarith only [lt,h j hj]

theorem stopped (stable : Stable F) (desc : ¬Clear F i) (o : Bool) :
    enabled F i (Scale.pattern (thresholds F) 2) o = false ∨ 1/2 ≤ exit F i o := by
  obtain ⟨j,hj,hji⟩ := first_ancestor desc
  let D : Subtree.Part (f j).zone := ⟨(f i).zone,(f i).block.inhabited,hji.2.2⟩
  have eq : F.lower i = F.lower j := congrArg F.φ hji.2.1.symm
  have alt : exit F j false < 1/2 ∨ exit F j true < 1/2 :=
    or_iff_not_imp_left.mpr fun h => lt_of_not_ge (fun he => hj.2 ⟨le_of_not_gt h,he⟩)
  rcases alt with low|low <;> cases o
  · exact .inl (disabled F i _ j hji low)
  · right
    change 1/2 ≤ outgoing (opposite x (F.lower i)) (f i).zone
    rw [eq]
    exact ((stable j hj).1 low D).le
  · right
    change 1/2 ≤ outgoing (F.lower i) (f i).zone
    rw [eq]
    exact ((stable j hj).2 low D).le
  · exact .inl (disabled F i _ j hji low)

def ordinaryLines (L : ℚ) : Lines := fun P o =>
  usual (f i).W L (input F i o) (exit F i o) P (enabled F i P o)

theorem ordinary_value (L : ℚ) (σ : ℝ) (o : Bool) :
    Scale.value (lift (ordinaryLines F i L)) (thresholds F) σ o =
      fee (f i).W L (input F i o) (exit F i o) (thresholds F) σ
        (enabled F i (Scale.pattern (thresholds F) σ) o) := rfl

end ATSP.Local
