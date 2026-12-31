/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeTicketTable
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # A common polynomial capacity bound for every ticket type -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Prices.Compact

open Finset EulerStack

private theorem unit_mass {V E : Type} [Fintype E] (p : Ports V E) (i : E) :
    p.mass i ≤ 1 :=
  (single_le_sum (f := p.mass) (fun j _ => p.nonneg j) (mem_univ i)).trans_eq p.unit

namespace Packet
variable {A : Type} (z : Packet A)

theorem flow_bound (e : z.J) : Return.flow z.C z.P z.σ e ≤ (limit z.n : ℚ) := by
  have hn := z.s.isLt
  have hh : 3 ≤ limit z.n := by unfold limit; omega
  have hi : (3 : ℚ) ≤ limit z.n := by exact_mod_cast hh
  rw [Return.flow_eq]
  refine le_trans ?_ hi
  rcases e with (_|a)|a|a|v|a
  · exact z.hu
  · rw [amount,ReturnPlan.physical]
    linarith [(z.P.feasible a.1).nonneg a.2,unit_mass (exitPorts z.feas a.1.val).trim a.2]
  · rw [amount]
    linarith [(z.P.feasible a.1).capacity a.2,unit_mass (exitPorts z.feas a.1.val).trim a.2]
  · rw [amount]
    linarith [(z.P.feasible a.1).capacity a.2,unit_mass (exitPorts z.feas a.1.val).trim a.2]
  · exact (by decide : (1:ℚ) ≤ 3)
  · rw [amount,couple,Rooted.q]
    have b := (exitPorts z.feas a.1.1.val).trim.nonneg a.1.2
    have d := (exitPorts z.feas (z.C.next a.1.1).val).trim.nonneg a.2
    have h := mul_le_mul (show z.σ - 2 ≤ 1 by linarith [z.hu])
      (unit_mass (exitPorts z.feas a.1.1.val).trim a.1.2) b zero_le_one
    exact (mul_le_mul h (unit_mass (exitPorts z.feas (z.C.next a.1.1).val).trim a.2) d (by linarith)).trans (by linarith)
end Packet

namespace Wiring

theorem ceil_eq {q : ℚ} {n : ℕ} (h : q ≤ n) : EulerStack.copies n q = ⌈q⌉.toNat := by
  rw [Int.ceil_toNat,← EulerStack.copies_eq (Nat.ceil_le.mpr h)]
  unfold EulerStack.copies
  have a : (fun i : ℕ => decide ((i : ℚ) < q)) =
      (fun i : ℕ => decide ((i : ℚ) < (⌈q⌉₊ : ℚ))) := by
    funext i
    simp [Nat.lt_ceil]
  rw [a]

end Wiring

end ATSP.Runtime.ReturnTime
