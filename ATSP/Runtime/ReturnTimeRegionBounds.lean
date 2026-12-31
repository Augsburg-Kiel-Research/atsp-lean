/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRegionCodes
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The LP capacity bound survives subdivision, splitting and clipping -/

set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Prices Scaled Deletion
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices HasOrder)

namespace Region

open Network.Portions EulerStack

namespace Task
variable (z : Task) (bound : ∀ a, z.q.x a ≤ (Capacity.cap (Fintype.card (Fin z.n)) : ℚ))

include bound in
theorem primal_bound (a : V z.n × V z.n) : z.x a ≤ (Capacity.cap z.n : ℚ) := by
  have hn := z.q.s.isLt
  have hu : 1 ≤ Capacity.cap z.n := by unfold Capacity.cap n; omega
  have hv : (1:ℚ) ≤ Capacity.cap z.n := by exact_mod_cast hu
  have hh (i : Fin z.n × Fin z.n) : z.q.x i ≤ (Capacity.cap z.n : ℚ) := by
    simpa only [Fintype.card_fin] using bound i
  have hz : (0:ℚ) ≤ Capacity.cap z.n := Nat.cast_nonneg _
  unfold x directed
  rcases orient z.B.o a with ⟨_|i,_|j⟩
  · exact hz
  · rw [subdivide]; split <;> first | exact hv | exact hz
  · rw [subdivide]; split <;> first | exact hv | exact hz
  · exact hh _

include bound in
theorem amount_bound (a : z.net.Label) : z.net.line.amount a ≤ (EulerStack.limit z.n : ℚ) := by
  have hx := z.primal_bound bound a.1
  have hk : portion z.net.positions z.x a ≤ (Capacity.cap z.n : ℚ) := by
    unfold portion delta
    split
    · next h =>
        exact max_le (Nat.cast_nonneg _) ((sub_le_self _ (prev_nn _ _)).trans (h.trans hx))
    · exact Nat.cast_nonneg _
  have he : 3 * Capacity.cap z.n ≤ EulerStack.limit z.n := Nat.le_succ _
  refine le_trans ?_ (Nat.cast_le.mpr he)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul z.q.hu hk (portion_nn _ _ _) (by decide)

include bound in
theorem mass_bound (i : z.J) : z.graph.mass i ≤ (EulerStack.limit z.n : ℚ) := by
  change (Return.clipped z.B).flow i ≤ _
  rcases i with w|w|k
  · exact z.amount_bound bound w.1
  · rw [Clip.flow]
    split
    · exact z.amount_bound bound w.1
    · exact Nat.cast_nonneg _
  · have h : 1 ≤ EulerStack.limit z.n := Nat.succ_pos _
    exact (z.D.load_bounds k).2.trans (by exact_mod_cast h)

end Task
end Region

end ATSP.Runtime.ReturnTime
