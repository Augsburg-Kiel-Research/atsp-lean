/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlatIndex
public import ATSP.Runtime.MetricTape
public import ATSP.Runtime.BoundCapped
public import ATSP.Runtime.TapeOptimum

/-! # The objective and cap for the first compact LP -/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Flat
open Turing.MultiTapeTM ComputableInPolyTime

def cost (n : ℕ) (l : List ℚ) (j : Key) :=
  if j.1 = 0 then -l.getD (j.2.2.1*n + j.2.2.2) 0 else 0

theorem cost_time :
    ComputableInPolyTime (fun z : (ℕ × List ℚ) × Key => cost z.1.1 z.1.2 z.2)
      (encProd (encProd encUnary (encList encRat)) keyEnc) encRat := by
  unfold keyEnc
  polytime [cost]

theorem cap_time :
    ComputableInPolyTime (fun n => (Capacity.cap n : ℚ)) encUnary encRat := by
  have hn := id' (encIn := encUnary)
  exact rat_natCast.comp (unary_to_binary.comp (unary_add' (unary_mul' hn hn) hn))

theorem cost_eq {n : ℕ} (c : DirectedMetric (Fin n)) (j : Compact.Col (Fin n)) :
    cost n (MetricTape.entries c) (col j) = Bound.Capped.objective c j := by
  rcases j with ⟨i,j⟩|⟨i,j⟩|⟨t,i,j⟩|⟨t,i,j⟩|⟨i,j⟩
  · show -(MetricTape.entries c).getD (i.val*n + j.val) 0 = -c.cost i j
    rw [List.getD_eq_getElem?_getD,MetricTape.read]
    rfl
  all_goals
    simp [cost,col,Bound.Capped.objective,Compact.objective]

end ATSP.Runtime.Flat
