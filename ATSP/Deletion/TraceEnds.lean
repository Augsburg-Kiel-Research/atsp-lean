/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Relaxed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Separate conservation at the two ends of the physical segment -/

@[expose] public section
namespace ATSP.Deletion
open Finset Network Network.Portions Network.Stages
variable {V : Type*} [DecidableEq V] [Fintype V] {B S W M : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n}

noncomputable section

def Trace.relax (s : Trace F M) : Relaxed F M where
  p := s.p
  rules := s.rules
  left := s.y
  right := s.y
  active g := s.z (.inr g)
  agree := fun _ _ => rfl
  valid := fun e he => s.valid (a := e.1) (k := e.2) (he.elim id id)
  bal := by
    intro w
    have h := s.bal w
    simp only [net,mul_sub,sum_sub_distrib] at h
    exact sub_eq_zero.mp h
  color := fun _ h _ _ _ => s.color h
  required := s.required
  incoming := fun _ => s.incoming
  outgoing := fun _ => s.outgoing
  entered := fun _ _ => s.entered
  joined := s.joined.2

namespace Relaxed
variable (s : Relaxed F M)
abbrev A := Layout.Labels s.p
abbrev E := Link s.A (n+n)
abbrev line := lines x (Layout.table s.p)
abbrev ins (a : s.A) (k : Fin (n+1)) := s.right (a,input k)
abbrev outs (a : s.A) (k : Fin (n+1)) := s.left (a,output k)
abbrev head (a : s.A) (i : Fin n) :=
  ((s.p i).headBand i a.1).useAt (x a.1) a.2
abbrev tail (a : s.A) (i : Fin n) :=
  ((s.p i).tailBand i a.1).useAt (x a.1) a.2

theorem input_eq (a : s.A) (i : Fin n) : s.line.action a (Fin.natAdd n i) = s.head a i := by
  simp only [line,lines,Layout.table,Fin.addCases_right,head]

theorem output_eq (a : s.A) (i : Fin n) : s.line.action a (Fin.castAdd n i.rev) = s.tail a i := by
  simp only [line,lines,Layout.table,Fin.addCases_left,tail]
  rw [Fin.rev_rev]

theorem mid {a : s.A} (hu : a.1.1 ∈ F.W i) (hv : a.1.2 ∈ F.W i) :
    s.ins a 0 = s.outs a 0 := by
  unfold ins outs
  rw [middle]
  exact (s.agree _ (.inr ⟨i,hu,hv⟩)).symm

theorem left_ok {a : s.A} {k} (h : s.left (a,k) ≠ 0) : 0 < a.2.val ∧ a.2.val ≤ x a.1 :=
  s.valid _ (.inl h)

theorem right_ok {a : s.A} {k} (h : s.right (a,k) ≠ 0) : 0 < a.2.val ∧ a.2.val ≤ x a.1 :=
  s.valid _ (.inr h)

theorem after_in (a : s.A) (i : Fin n) :
    s.left (a,(Fin.natAdd n i).succ) = s.right (a,(Fin.natAdd n i).succ) :=
  s.agree _ (.inl (by
    intro h
    have he := congrArg Fin.val h
    simp [Layout.center] at he
    omega))

theorem after_out (a : s.A) (i : Fin n) :
    s.left (a,(Fin.castAdd n i.rev).castSucc) = s.right (a,(Fin.castAdd n i.rev).castSucc) :=
  s.agree _ (.inl (ne_of_lt (show (Fin.castAdd n i.rev).castSucc < Layout.center n from i.rev.isLt)))

theorem bypass {a : s.A} {i : Fin (n+n)} (hn : s.line.action a i = none) :
    s.right (a,i.castSucc) = s.left (a,i.succ) := by
  classical
  let p : Ports V s.A (Gate n) (n+n) → ℚ := Sum.elim (Sum.elim (fun _ => 0)
    (fun q => if q.1 = a ∧ q.2 = i then 1 else 0)) (fun _ => 0)
  have ht (e : s.A) (j : Fin (n+n)) (b : Bool) :
      p (s.line.tap e j b) = if e = a ∧ j = i then 1 else 0 := by
    by_cases he : e = a ∧ j = i
    · obtain ⟨rfl,rfl⟩ := he
      simp [Line.tap,hn,p]
    · unfold Line.tap
      cases s.line.action e j <;> simp [he,p]
  have he : (∑ e, s.left e * p (s.line.wire e).1) =
      ∑ e, s.right e * p (s.line.wire e).2 := s.bal p
  have empty (v : V) : p (.inl (.inl v)) = 0 := rfl
  conv at he => lhs; rw [Fintype.sum_prod_type]
  conv at he => rhs; rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ (fun k => s.left (_,k) * _),
    Fin.sum_univ_castSucc (fun k => s.right (_,k) * _),Line.start,Line.stop,
    Line.before,Line.after,ht,empty,mul_zero,zero_add,add_zero] at he
  simpa [mul_ite,ite_and] using he.symm

theorem input_bypass (a : s.A) (i : Fin n) (h : s.line.action a (Fin.natAdd n i) = none) :
    s.ins a i.castSucc = s.ins a i.succ := by
  unfold ins
  rw [in_before,in_after,s.bypass h,s.after_in]

theorem output_bypass (a : s.A) (i : Fin n) (h : s.line.action a (Fin.castAdd n i.rev) = none) :
    s.outs a i.castSucc = s.outs a i.succ := by
  unfold outs
  rw [out_before,out_after,← s.bypass h,← s.after_out]

include s in
theorem walks : WalkMarks f M := by
  intro i
  obtain ⟨e,he,h⟩ := s.incoming _ (s.required i)
  obtain ⟨d,hd,h'⟩ := s.outgoing _ (s.required i)
  have hc := (s.joined _ (s.required i) _ _ he hd h h').2.1
  have hc' : ∀ k ∈ ((f i).i :: (f i).l).toFinset,
      s.line.right (Layout.center n) e ∈ M ↔ k ∈ M := hc
  exact fun a ha b hb => (hc' _ hb).mp ∘ (hc' _ ha).mpr

end Relaxed
end

end ATSP.Deletion
