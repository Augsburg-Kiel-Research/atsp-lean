/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Clip
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integral gate labels and endpoint positions after opening wires -/

@[expose] public section
noncomputable section
namespace ATSP.Path.Rooted
open Finset Prices Network
variable {U E G V : Type*} [Fintype E] [Fintype G] [DecidableEq G]

namespace Clip
variable {A : Gates U E G} {D : Clip V A} {z : Joint E G → ℚ}

theorem left_int (h : D.Free z) (e : E) : ∃ k : ℕ, left z e = k := h.1.1 _

theorem right_int (h : D.Free z) (e : E) : ∃ k : ℕ, D.right z e = k := by
  unfold right
  split <;> exact h.1.1 _

theorem left_pos (h : D.Free z) {e : E} (he : left z e ≠ 0) : 0 < A.amount e :=
  h.1.2.2.1 (.inl e) he

theorem right_pos (h : D.Free z) {e : E} (he : D.right z e ≠ 0) : 0 < A.amount e := by
  unfold right at he
  split at he
  · next hc =>
    have hp := h.1.2.2.1 _ he
    simpa only [part,flow,ite_eq_left hc] using hp
  · exact h.1.2.2.1 _ he

theorem free_bal (h : D.Free z) (p : U ⊕ G → ℚ) :
    (∑ e, left z e * p (A.wire e).1) = ∑ e, D.right z e * p (A.wire e).2 := by
  let w : U ⊕ G × Bool → ℚ := Sum.elim (p ∘ Sum.inl) fun q => p (.inr q.1)
  have he (v : U ⊕ G) (b : Bool) : w (port b v) = p v := by
    cases v <;> rfl
  have hh (g : G) : w (.inr (g,false)) = w (.inr (g,true)) := rfl
  have hb := projected h w
  simp only [he,hh,sub_self,mul_zero,sum_const_zero,add_zero] at hb
  exact sub_eq_zero.mp hb

theorem right_load (h : D.Free z) (g : G) :
    throughput (fun e => (A.wire e).2) (D.right z) g = gateFlow z g := by
  let p : U ⊕ G × Bool → ℚ :=
    Sum.elim (fun _ => 0) (fun u => if u.2 = false ∧ u.1 = g then 1 else 0)
  have hl (a : U ⊕ G) : p (port true a) = 0 := by cases a <;> simp [p,port]
  have hr (a : U ⊕ G) : p (port false a) =
      Sum.elim (fun _ => 0) (fun i => if i = g then 1 else 0) a := by
    cases a <;> simp [p,port]
  have he : ∑ i, gateFlow z i * (p (.inr (i,false)) - p (.inr (i,true))) = gateFlow z g := by
    simp [p,mul_ite]
  have hb := projected h p
  simp only [hl,hr,he,mul_zero,sum_const_zero,zero_sub] at hb
  exact neg_add_eq_zero.mp hb

theorem left_load (h : D.Free z) (g : G) :
    throughput (fun e => (A.wire e).1) (left z) g = gateFlow z g :=
  (free_bal h (Sum.elim (fun _ => 0) (fun i => if i = g then 1 else 0))).trans (right_load h g)

theorem one (h : D.Free z) (g : G) : gateFlow z g ≤ 1 :=
  h.1.2.2.2 (.inr (.inr g)) (A.load_le _)

theorem required (h : D.Free z) (g : G) (hf : A.fixed g) : gateFlow z g = 1 :=
  h.1.2.1 (.inr (.inr g)) hf

theorem entered (h : D.Free z) (g : G) (e : E) (he : (A.wire e).2 = .inr g)
    (hu : D.right z e ≠ 0) : gateFlow z g ≠ 0 :=
  ((label_for (d := fun e => (A.wire e).2) (right_int h) he hu).trans_eq (right_load h g)).ne'

theorem positive (h : D.Free z) {g : G} (hg : gateFlow z g ≠ 0) : 0 < gateFlow z g := by
  obtain ⟨k,hk⟩ := h.1.1 (.inr (.inr g))
  exact (le_of_le_of_eq (Nat.cast_nonneg k) hk.symm).lt_of_ne (Ne.symm hg)

theorem positions {X : Type*} (h : D.Free z) (r : X) (l u : E → X) :
    ∃ a b : G → X, (∀ e g, (A.wire e).2 = .inr g → D.right z e ≠ 0 → a g = u e) ∧
      (∀ e g, (A.wire e).1 = .inr g → left z e ≠ 0 → b g = l e) ∧
      ∀ g, gateFlow z g ≠ 0 →
        (∃ i, (A.wire i).2 = .inr g ∧ D.right z i ≠ 0 ∧ a g = u i) ∧
        (∃ j, (A.wire j).1 = .inr g ∧ left z j ≠ 0 ∧ b g = l j) := by
  obtain ⟨a,ha,ha'⟩ := Network.locate (d := fun e => (A.wire e).2) (right_int h)
    (fun g => (right_load h g).trans_le (one h g)) r u
  obtain ⟨b,hb,hb'⟩ := Network.locate (d := fun e => (A.wire e).1) (left_int h)
    (fun g => (left_load h g).trans_le (one h g)) r l
  refine ⟨a,b,ha,hb,fun g hg => ?_⟩
  have hp := positive h hg
  obtain ⟨i,hi,hi',ha⟩ := ha' g (hp.trans_eq (right_load h g).symm)
  obtain ⟨j,hj,hj',hb⟩ := hb' g (hp.trans_eq (left_load h g).symm)
  exact ⟨⟨i,hi,hi'.trans_ne one_ne_zero,ha⟩,⟨j,hj,hj'.trans_ne one_ne_zero,hb⟩⟩

end Clip
end ATSP.Path.Rooted
