/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Shift
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Endpoint reductions using the full reverse saving -/

@[expose] public section
namespace ATSP.Path.Short
open Finset ATSP.Local Rank

/-- Three supporting planes used in the path certificate. -/
structure Planes (x y : Point) (δ r : ℚ) : Prop where
  small : x.before 0.2 + y.after 0.22 + 0.36*δ ≤ r
  tilted : x.before 0.2 + y.after 0.33 + 0.305*δ - 0.00095 ≤ r
  steep : x.before 0.5 + y.after 0.22 + 0.22*δ ≤ r

/-- Here P and Q save on only one arm each. The opposite orientation
can always take P. Keeping P itself avoids the case split in (52). -/
structure Cuts (x y : Point) (P Q f g m δ : ℚ) : Prop where
  in_bound : x.F ≤ P + f/2
  out_bound : y.J ≤ Q + (1-Q)*g/2
  Ppos : 0 ≤ P
  Qpos : 0 ≤ Q
  Qle : Q ≤ 1
  fpos : 0 ≤ f
  gpos : 0 ≤ g
  dpos : 0 ≤ δ
  both : f+g ≤ m
  pay : Q+δ ≤ m

namespace Cuts

variable {x y : Point} {P Q f g m δ : ℚ} (w : Cuts x y P Q f g m δ)

include w

theorem planes : Planes x y δ (x.a + y.b + (P + rate*m)/2) := by
  obtain ⟨hl,hr,hp,hq,hq',hf,hg,hd,hm,hu⟩ := w
  have hJ : y.J ≤ Q + g/2 := by linarith only [hr,mul_nonneg hq hg]
  constructor <;> unfold Point.before Point.after rate
  · linarith only [hl,hJ,hp,hq,hf,hm,hu]
  · rcases le_total (0.33*(1-Q)) 0.2 with he|he
    · linarith only [hl,hr,hp,hq,hd,hm,hu,mul_le_mul_of_nonneg_right he hg]
    · have cmp := mul_le_mul_of_nonneg_left hm
        (mul_nonneg (by norm_num : (0:ℚ) ≤ 0.33) (sub_nonneg.mpr hq'))
      have extra := mul_le_mul_of_nonneg_left hu hq
      linarith only [hl,hr,hp,hu,cmp,extra,mul_nonneg hq hd,mul_le_mul_of_nonneg_right he hf,
        sq_nonneg (33*Q-2.5)]
  · linarith only [hl,hJ,hg,hm,hu]

theorem reverse :
    x.a + y.b + rate/2*(x.F+y.J+δ-(f+g)/2) ≤ x.a + y.b + (P+rate*m)/2 := by
  unfold rate
  linarith only [w.in_bound,w.out_bound,w.Ppos,w.pay,mul_nonneg w.Qpos w.gpos]

end Cuts

end ATSP.Path.Short
