/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OfferMatrix
public import ATSP.Runtime.OptimizeTariff

/-! # Coefficient sizes of a local offer

Only the charge row uses non-unit coefficients. Reading its width and
the width of the right-hand side suffices for the solver. Both widths
are bounded in terms of the primitive entries of the local input.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.OfferLP
open Finset Matrix Local Scaled
open ATSP.Runtime.Compact (Bits)
open ATSP.Prices.Compact.TariffLP (product_bits)

variable {V : Type} [DecidableEq V] {k : ℕ}

def Mode.Small (m : Mode V) (k : ℕ) : Prop :=
  match m with
  | .high _ => True
  | .low _ d _ => Bits d k
  | .stopped _ u => ∀ q, Bits (u q) k

namespace Input

structure Small (z : Input V) (k : ℕ) : Prop where
  cap : ∀ q, Bits (z.cap q) k
  gate : Bits z.τ k
  scale : Bits z.σ k
  budget : Bits z.budget k
  mode : z.mode.Small k
  enter : ∀ v g, Bits (z.a.enter v g) k
  leave : ∀ v g, Bits (z.a.leave v g) k
  central : ∀ g, Bits (z.a.central g) k

variable {z : Input V}

omit [DecidableEq V] in
theorem Small.bill (h : z.Small k) (j : Col V) :
    Bits (bill z j) (4*k+1) := by
  apply Bits.ite
  · exact ((product_bits h.scale (h.enter _ _)).add
      (product_bits (h.central _) h.scale)).mono (by omega)
  · exact (product_bits h.scale (h.leave _ _)).mono (by omega)

omit [DecidableEq V] in
theorem Small.bounds (h : z.Small k) (q : Port V) :
    Bits (z.mode.lower z.cap q) k ∧ Bits (z.mode.upper z.cap q) k := by
  have hm := h.mode
  cases he : z.mode with
  | high => exact ⟨Bits.zero _,h.cap _⟩
  | low => exact ⟨Bits.ite (h.cap _) (Bits.zero _),h.cap _⟩
  | stopped b u =>
    rw [he] at hm
    refine ⟨Bits.zero _,?_⟩
    change Bits (min (z.cap q) (u q)) k
    rcases le_total (z.cap q) (u q) with le|le
    · rw [min_eq_left le]; exact h.cap q
    · rw [min_eq_right le]; exact hm q

omit [DecidableEq V] in
theorem Small.target (h : z.Small k) : Bits z.mode.target k := by
  have hm := h.mode
  cases he : z.mode with
  | high => exact Bits.zero _
  | low => rw [he] at hm; exact hm
  | stopped => exact Bits.zero _

omit [DecidableEq V] in
theorem box_rhs {l u : ℚ} (hl : Bits l k) (hu : Bits u k)
    (a d : Col V → ℚ) (i : Bool × Bool) :
    Bits (box l u a d i).2 k := by
  rcases i with ⟨(_|_),(_|_)⟩
  · exact hl.neg
  · exact hu
  · exact Bits.zero _
  · exact Bits.zero _

theorem Small.rhs (h : z.Small k) (i : Row V) : Bits (z.rhs i) k := by
  rcases i with j|j|⟨q,i⟩|⟨g,i⟩|(_|(_|_))
  · exact Bits.zero _
  · exact Bits.zero _
  · exact box_rhs (h.bounds q).1 (h.bounds q).2 (port true q) (port false q) i
  · have hl : Bits (z.floor g) k := Bits.ite h.gate (Bits.zero _)
    exact box_rhs hl h.gate (OfferLP.gate true g) (OfferLP.gate false g) i
  · exact h.budget
  · exact h.target.neg
  · exact h.target

omit [DecidableEq V] in
theorem box_bits {a d : Col V → ℚ} {j : Col V} (ha : Bits (a j) 0) (hd : Bits (d j) 0)
    (l u : ℚ) (i : Bool × Bool) :
    Bits ((box l u a d i).1 j) 1 := by
  rcases i with ⟨(_|_),(_|_)⟩
  · exact ha.neg.mono (by decide)
  · exact ha.mono (by decide)
  · exact ha.sub hd
  · exact hd.sub ha

theorem matrix_bound (lo : 1 ≤ k) (h : ∀ j, Bits (bill z j) k) (i : Row V) (j : Col V) :
    Bits (z.matrix i j) k := by
  have base (i : Col V) : Bits ((Pi.single i 1 : Col V → ℚ) j) k := by
    rw [Pi.single_apply]
    exact Bits.ite (Bits.one.mono (Nat.zero_le _)) (Bits.zero _)
  have st : Bits (stock z.mode j) k := by
    cases z.mode
    · exact Bits.zero _
    · exact Bits.ite (Bits.one.mono (Nat.zero_le _)) (Bits.zero _)
    · exact Bits.zero _
  rcases i with r|r|⟨q,i⟩|⟨g,i⟩|(_|(_|_))
  · exact (base r).neg
  · change Bits ((if z.allowed r then 0 else Pi.single r 1 : Col V → ℚ) j) k
    split
    · exact Bits.zero _
    · exact base r
  · have hp (b) : Bits (port b q j) 0 := Bits.ite Bits.one (Bits.zero _)
    exact (box_bits (hp true) (hp false) _ _ i).mono lo
  · have hg (b) : Bits (gate b g j) 0 := Bits.ite Bits.one (Bits.zero _)
    exact (box_bits (hg true) (hg false) _ _ i).mono lo
  · exact h _
  · exact st.neg
  · exact st

variable [Fintype V] (z : Input V)

def width := max 1 (max (Optimize.width (bill z)) (Optimize.width z.rhs))

theorem matrix_bits (i : Row V) (j : Col V) : Bits (z.matrix i j) z.width :=
  matrix_bound (le_max_left _ _) (fun q =>
    (Optimize.width_bits (bill z) q).mono ((le_max_left _ _).trans (le_max_right _ _))) i j

theorem rhs_bits (i : Row V) : Bits (z.rhs i) z.width :=
  (Optimize.width_bits z.rhs i).mono ((le_max_right _ _).trans (le_max_right _ _))

theorem width_bound (h : z.Small k) : z.width ≤ 4*k+2 :=
  max_le (by omega) (max_le (Optimize.width_bound h.bill)
    ((Optimize.width_bound h.rhs).trans (by omega)))

end Input
end ATSP.Runtime.OfferLP
