/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Oriented
import Mathlib.Tactic.Linarith

/-! # Realization of the affine price at every active node -/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path Scaled

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {n : ℕ} {f : Fin n → Node x Y}
    {π : V → ℚ} {c : DirectedMetric V}
    {F : Control f S} {i : Fin n} {P : Finset ℚ} {σ τ : ℚ} {r : Line}

theorem GenericDecision.eval_low (a : GenericDecision x φ Y S T) (h : lowAt (outgoing φ T) P) :
    evalAt (fun Q => a.lines Q false) P σ = a.column (σ*incoming φ T) a.k := by
  rw [GenericDecision.column_eq]
  simp only [evalAt,GenericDecision.lines,quoted,Bool.false_eq_true,↓reduceIte,h,
    GenericDecision.cost,GenericDecision.first,GenericDecision.last,GenericDecision.point]
  ring

theorem GenericDecision.eval_high (a : GenericDecision x φ Y S T) (h : ¬lowAt (outgoing φ T) P) :
    evalAt (fun Q => a.lines Q false) P σ = a.L*(a.cost+a.U-(a.first.k+a.last.g)) := by
  rw [a.U_eq]
  simp only [evalAt,GenericDecision.lines,quoted,Bool.false_eq_true,↓reduceIte,h,mul_zero,
    add_zero,GenericDecision.cost,GenericDecision.first,GenericDecision.last]

theorem GenericDecision.eval_reverse (a : GenericDecision x φ Y S T) :
    evalAt (fun Q => a.lines Q true) P σ =
      a.L*(a.cost+a.U-Certificate.Tour.Table.armAt a.first a.last a.r) := by
  rw [a.U_eq]
  simp only [evalAt,GenericDecision.lines,quoted,↓reduceIte,mul_zero,add_zero,GenericDecision.cost,
    GenericDecision.first,GenericDecision.last]

def Live (F : Control f S) (i : Fin n) (P : Finset ℚ) (σ τ C : ℚ) :=
  ∃ z : Offer (f i) (F.lower i) σ τ C,
    (¬low F P i → z.p.Only false true) ∧ (low F P i → ∃ b, Reservation z.p b (F.d i))

theorem Oriented.live (hr : Oriented F i r) (v : ValidPattern F P σ τ)
    (h : System 0 (arcCost c) x Y π) (awake : Awake F (low F P) i) :
    Live F i P σ τ (evalAt r P σ) := by
  classical
  have sp := F.split (F.W i)
  cases hr with
  | regular L hd =>
    have eq : evalAt (fun Q => ordinaryLines F i L Q false) P σ =
        (f i).W + 2*L + σ*(if low F P i then 2*F.d i*L else 0) := by
      simp only [evalAt,ordinaryLines,usual,enabled_eq.mpr awake,true_and]
      split_ifs with h1 h2 h2
      · rfl
      · exact False.elim (h2 h1)
      · exact False.elim (h1 h2)
      · rfl
    rw [eq]
    by_cases hl : low F P i
    · rw [ite_eq_left hl]
      obtain ⟨z,hz⟩ := ordinary_low F.feasible (F.proper i) sp.nonneg sp.le
        v.tau v.unit v.half (F.mass i).2 (v.active i hl).1 (H := f i) hd
      exact ⟨z,fun hn => False.elim (hn hl),fun _ => ⟨_,hz⟩⟩
    rw [ite_eq_right hl,mul_zero,add_zero]
    obtain ⟨z,hz⟩ := ordinary_high sp.nonneg sp.le v.tau v.unit (v.inactive i hl) (H := f i) hd
    exact ⟨z,fun _ => hz,fun h => False.elim (hl h)⟩
  | @direct S' T _ a ht hp =>
    have eq : low F P i ↔ lowAt (outgoing (F.lower i) T) P := by
      rw [low,Control.e,hp.1]
    by_cases hl : low F P i
    · rw [a.eval_low (eq.mp hl)]
      have le := (v.active i hl).1
      rw [Control.e,hp.1] at le
      obtain ⟨z,hz⟩ := a.direct_low hp h ht v.pos.le v.unit le v.half
      exact ⟨z,fun hn => False.elim (hn hl),fun _ => by rw [show F.d i = incoming (F.lower i) T from congrArg (incoming (F.lower i)) hp.1]; exact hz⟩
    rw [a.eval_high (mt eq.mpr hl)]
    have le := v.inactive i hl
    rw [Control.e,hp.1] at le
    obtain ⟨z,hz⟩ := a.direct_high hp h ht v.unit v.tau.le le
    exact ⟨z,fun _ => hz,fun h => False.elim (hl h)⟩
  | @back S' T ρ _ he a ht hp =>
    have sp' := sp.reversed F.feasible
    have low' := a.low
    rw [he,← hp.1] at low'
    have high := (one_high F i).resolve_right low'.not_ge
    have hl : ¬low F P i := fun hi => (v.active i hi).2.not_ge high
    rw [a.eval_reverse]
    obtain ⟨z,hz⟩ := a.back_high hp (reverse_system h F.feasible) ht (rev_feasible F.feasible)
      (by rw [he]; exact sp'.nonneg) (by rw [he]; exact sp'.le) v.unit v.tau.le v.half
    have eq : opposite (rev x) ρ = F.lower i := by rw [he,opposite_twice]
    generalize opposite (rev x) ρ = ψ at z hz eq
    subst ψ
    exact ⟨z,fun _ => hz,fun h => False.elim (hl h)⟩

theorem Oriented.stopped (hr : Oriented F i r) (v : ValidPattern F P σ τ)
    (inactive : ¬Awake F (low F P) i)
    (b : Bool) (res : Amount V) (hn : ∀ a, 0 ≤ res a) (hu : ∀ a, res a ≤ x (if b then a else a.swap))
    (hm : ∑ a, res a ≤ 1 - τ) :
    ∃ z : Offer (f i) 0 σ τ (evalAt r P σ), z.p.Only b false ∧
      ∀ a, z.p.selected (b,false,a) ≤ x (if b then a else a.swap) - res a := by
  cases hr with
  | regular L hd =>
    have off : enabled F i P false = false :=
      Bool.eq_false_iff.mpr (fun he => inactive (enabled_eq.mp he))
    have eq : evalAt (fun Q => ordinaryLines F i L Q false) P σ = (f i).W + 2*L := by
      simp only [evalAt,ordinaryLines,usual,off,Bool.false_eq_true,false_and,↓reduceIte,mul_zero,add_zero]
    rw [eq]
    exact stopped_offer F.feasible (F.proper i) b res hn hu hm v.tau v.unit hd
  | direct hc | back hc => exact False.elim (inactive (v.awake hc))

end ATSP.Local
