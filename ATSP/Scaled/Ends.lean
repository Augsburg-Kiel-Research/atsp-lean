/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Observation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Uncut wires keep their value -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Network.Portions Network.Stages Deletion

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {B S W M : Finset V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n} {σ τ : ℚ}
    {D : Ledger x (fun i => (f i).zone) σ τ}

set_option synthInstance.maxSize 512

variable {H : Fin n → Prop} {u v : V}
namespace Observation
variable (s : Observation F D M)

abbrev ins (a : D.Label) (k : Fin (n+1)) := s.r (a,input k)
abbrev outs (a : D.Label) (k : Fin (n+1)) := s.l (a,output k)

theorem mid {a : D.Label} (hu : a.1.1 ∈ F.W i) (hv : a.1.2 ∈ F.W i) :
    s.ins a 0 = s.outs a 0 := by
  unfold ins outs
  rw [middle]
  exact (s.agree _ (.inr ⟨i,hu,hv⟩)).symm

theorem left_ok {a : D.Label} {k : Fin (n+n+1)} (h : s.l (a,k) ≠ 0) : 0 < a.2.val ∧ a.2.val ≤ x a.1 :=
  D.valid (a := a) (s.valid (a,k) (.inl h))

theorem right_ok {a : D.Label} {k : Fin (n+n+1)} (h : s.r (a,k) ≠ 0) : 0 < a.2.val ∧ a.2.val ≤ x a.1 :=
  D.valid (a := a) (s.valid (a,k) (.inr h))

theorem after_in (a : D.Label) (i : Fin n) :
    s.l (a,(Fin.natAdd n i).succ) = s.r (a,(Fin.natAdd n i).succ) :=
  s.agree _ (.inl (by
    intro h
    have he := congrArg Fin.val h
    simp [Layout.center] at he
    omega))

theorem after_out (a : D.Label) (i : Fin n) :
    s.l (a,(Fin.castAdd n i.rev).castSucc) = s.r (a,(Fin.castAdd n i.rev).castSucc) :=
  s.agree _ (.inl (ne_of_lt (show (Fin.castAdd n i.rev).castSucc < Layout.center n from i.rev.isLt)))

theorem bypass {a : D.Label} {i : Fin (n+n)} (hn : D.line.action a i = none) :
    s.r (a,i.castSucc) = s.l (a,i.succ) := by
  classical
  let p : D.port → ℚ := Sum.elim (Sum.elim (fun _ => 0)
    (fun q => if q.1 = a ∧ q.2 = i then 1 else 0)) (fun _ => 0)
  have ht (e : D.Label) (j : Fin (n+n)) (b : Bool) :
      p (D.line.tap e j b) = if e = a ∧ j = i then 1 else 0 := by
    by_cases he : e = a ∧ j = i
    · obtain ⟨rfl,rfl⟩ := he
      simp [Line.tap,hn,p]
    · unfold Line.tap
      cases D.line.action e j <;> simp [he,p]
  have he : (∑ e, s.l e * p (D.line.wire e).1) =
      ∑ e, s.r e * p (D.line.wire e).2 := s.bal p
  have empty (v : V) : p (.inl (.inl v)) = 0 := rfl
  conv at he => lhs; rw [Fintype.sum_prod_type]
  conv at he => rhs; rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ (fun k => s.l (_,k) * _),
    Fin.sum_univ_castSucc (fun k => s.r (_,k) * _),Line.start,Line.stop,
    Line.before,Line.after,ht,empty,mul_zero,zero_add,add_zero] at he
  simpa [mul_ite,ite_and] using he.symm

theorem input_bypass (a : D.Label) (i : Fin n) (h : D.line.action a (Fin.natAdd n i) = none) :
    s.ins a i.castSucc = s.ins a i.succ := by
  unfold ins
  rw [in_before,in_after,s.bypass h,s.after_in]

theorem output_bypass (a : D.Label) (i : Fin n) (h : D.line.action a (Fin.castAdd n i.rev) = none) :
    s.outs a i.castSucc = s.outs a i.succ := by
  unfold outs
  rw [out_before,out_after,← s.bypass h,← s.after_out]

end Observation

end ATSP.Scaled
