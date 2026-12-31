/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Touch
import Mathlib.Tactic.Linarith

/-! # A compulsory input, or an exit from the compulsory or outside gate -/

@[expose] public section
namespace ATSP.Deletion
open Finset Network Network.Portions Network.Stages
variable {V : Type*} [DecidableEq V] [Fintype V] {B S W M : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n}

namespace Relaxed
variable (s : Relaxed F M)


theorem exit_witness {k : Fin 3} (hk : k = 1 ∨ (s.p i).enter = 0)
    (he : ∃ e, (s.line.wire e).1 = .inr (i,k) ∧ s.left e ≠ 0 ∧
        s.line.left (Layout.center n) e ∈ M) (hne : k ≠ 2) :
    ∃ a : s.A, s.outs a i.castSucc ≠ 0 ∧ a.1.1 ∈ M ∧
      a.1.1 ∈ (f i).zone ∧ a.1.2 ∉ (f i).zone ∧
      ((k = 1 ∧ a.2.val ≤ (s.p i).takeOut a.1) ∨ (k = 0 ∧ a.2.val ≤ (s.p i).leave a.1)) := by
  obtain ⟨⟨a,j⟩,he,h,hm⟩ := he
  obtain ⟨ht,hu⟩ := s.left_ok h
  obtain ⟨l,g,hj,hl⟩ := s.line.output he
  change j = _ at hj
  subst j
  change s.line.action a l = _ at hl
  rw [Line.site] at hm
  cases l using Fin.addCases with
  | left b =>
    let j := b.rev
    have eq : b = j.rev := (Fin.rev_rev b).symm
    rw [eq,s.output_eq] at hl
    rw [eq,s.teq] at hm
    rw [eq,← out_before] at h
    obtain ⟨⟨hz,hn⟩,acts⟩ := s.tcut ht hu hl
    rcases acts with ⟨_,e,t⟩ | ⟨_,e,t⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨a,h,hm,hz,hn,.inl ⟨rfl,t⟩⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨a,h,hm,hz,hn,.inr ⟨rfl,t⟩⟩
  | right j =>
    rw [s.input_eq] at hl
    rcases (s.hcut ht hu hl).2 with ⟨_,e,_⟩|⟨_,e,t⟩
    · exact (hne (Prod.mk.inj e).2).elim
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [hk.resolve_left (by decide),Pi.zero_apply,sub_zero] at t
      exact (hu.not_gt t).elim

theorem entry_witness (hz : (s.p i).leave = 0) (hm : (f i).i ∈ M) :
    ∃ a : s.A, s.ins a i.castSucc ≠ 0 ∧ a.1.2 ∈ M ∧
      a.1.2 ∈ (f i).zone ∧ a.1.1 ∉ (f i).zone ∧
      x a.1 - (s.p i).enter a.1 < a.2.val := by
  obtain ⟨⟨a,j⟩,he,h⟩ := s.incoming _ (s.required i)
  have hc := (s.mandatory_in i he h).mpr hm
  obtain ⟨ht,hu⟩ := s.right_ok h
  obtain ⟨l,g,hj,hl⟩ := s.line.input he
  change j = _ at hj
  subst j
  change s.line.action a l = _ at hl
  cases l using Fin.addCases with
  | left b =>
    rw [← Fin.rev_rev b,s.output_eq] at hl
    rcases (s.tcut ht hu hl).2 with ⟨e,_,_⟩|⟨e,_,t⟩
    · exact (absurd (Prod.mk.inj e).2 (by decide))
    · have h' := (Prod.mk.inj e).1
      rw [← h',hz,Pi.zero_apply] at t
      exact (ht.not_ge t).elim
  | right j =>
    rw [s.input_eq] at hl
    obtain ⟨⟨hv,hn⟩,acts⟩ := s.hcut ht hu hl
    rcases acts with ⟨e,_,_⟩ | ⟨e,_,t⟩
    · exact (absurd (Prod.mk.inj e).2 (by decide))
    · have h' := (Prod.mk.inj e).1
      subst j
      rw [s.heq] at hc
      exact ⟨a,h,hc,hv,hn,t⟩

end Relaxed

end ATSP.Deletion
