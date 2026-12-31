/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Placement
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Witnesses on the original ports of each incident wire -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Network.Portions Network.Stages Deletion

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ}

set_option synthInstance.maxSize 512
namespace Ledger
variable (D : Ledger x T σ τ)

variable {D} {a : D.Label} {i : Fin n} {b : Bool} {g h : Local.G V}

theorem gate_range (ha : D.chooseGate i b a = some (g,h)) :
    ∃ l, 0 < (D.p i).arrive (portAt b l a.1) g ∧
      0 < (D.p i).depart (portAt b l a.1) h ∧
      (if l then a.2.val ≤ (D.p i).selected (portAt b true a.1)
       else x a.1 - (D.p i).selected (portAt b false a.1) < a.2.val) := by
  rcases Tile.used _ _ _ _ _ ha with hz|hz
  · exact ⟨true,hz⟩
  · exact ⟨false,hz⟩

theorem hits (ha : D.chooseGate i b a = some (g,h)) :
    (if b then a.1.2 else a.1.1) ∈ T i ∧ (if b then a.1.1 else a.1.2) ∉ T i := by
  obtain ⟨l,hg,_⟩ := gate_range ha
  have hp := Local.capacity_loc _ (hg.trans_le ((single_le_sum
    (f := (D.p i).arrive (portAt b l a.1)) (fun k _ => (D.p i).arrive_nn _ k)
    (mem_univ g)).trans ((D.p i).space _)))
  cases b <;> exact hp

omit [DecidableEq V] [Fintype V] in
theorem stamped {i : Fin n} {a : Action (Local.G V)} {g h : Key V n}
    (h₁ : tag i a = some (g,h)) :
    g.1 = i ∧ h.1 = i ∧ a = some (g.2,h.2) := by
  cases a with
  | none => contradiction
  | some p =>
    obtain ⟨u,v⟩ := p
    cases h₁
    exact ⟨rfl,rfl,rfl⟩

theorem focus {j : Fin (n+n)} {k k' : Key V n}
    (h₁ : D.line.action a j = some (k,k')) :
    k.1 = k'.1 ∧ ∃ q : Local.Port V, q.2.2.2 = D.right (a,j.castSucc) ∧
      0 < (D.p k.1).arrive q k.2 ∧ 0 < (D.p k'.1).depart q k'.2 := by
  cases j using Fin.addCases with
  | left v =>
    let i := v.rev
    have eq : v = i.rev := (Fin.rev_rev v).symm
    rw [eq,D.tail_eq] at h₁
    obtain ⟨he,hf,hg⟩ := stamped h₁
    obtain ⟨l,hl,hr,_⟩ := gate_range hg
    refine ⟨he.trans hf.symm,portAt false l a.1,?_,?_,?_⟩
    · rw [eq,right,Line.right,ite_eq_left (show (Fin.castAdd n i.rev).castSucc <
        Layout.center n from i.rev.isLt)]
      rfl
    · rw [he]; exact hl
    · rw [hf]; exact hr
  | right v =>
    rw [D.head_eq] at h₁
    obtain ⟨he,hf,hg⟩ := stamped h₁
    obtain ⟨l,hl,hr,_⟩ := gate_range hg
    refine ⟨he.trans hf.symm,portAt true l a.1,?_,?_,?_⟩
    · rw [right,Line.right,ite_eq_right (show ¬(Fin.natAdd n v).castSucc <
        Layout.center n from not_lt.mpr (Nat.le_add_right _ _))]
      rfl
    · rw [he]; exact hl
    · rw [hf]; exact hr

theorem left_port {e : D.E} {k : Key V n} (he : (D.line.wire e).1 = .inr k) :
    ∃ q : Local.Port V, q.2.2.2 = D.left e ∧ 0 < (D.p k.1).depart q k.2 := by
  obtain ⟨a,j⟩ := e
  obtain ⟨i,k',eq,h⟩ := D.line.output he
  change j = _ at eq
  subst j
  obtain ⟨_,q,he,_,hd⟩ := focus h
  exact ⟨q,he.trans (D.line.site _ _ _).symm,hd⟩

theorem right_port {e : D.E} {k : Key V n} (he : (D.line.wire e).2 = .inr k) :
    ∃ q : Local.Port V, q.2.2.2 = D.right e ∧ 0 < (D.p k.1).arrive q k.2 := by
  obtain ⟨a,j⟩ := e
  obtain ⟨i,k',eq,h⟩ := D.line.input he
  change j = _ at eq
  subst j
  obtain ⟨_,q,he,hd,_⟩ := focus h
  exact ⟨q,he,hd⟩

variable {z : D.E ⊕ Key V n → ℚ}
    {c : V → V → ℚ} {u v : V → Key V n → ℚ} {w : Key V n → ℚ}

theorem contacts (hz : (D.circuit c u v w).Rounding z) (p : D.Placement z)
    (k : Key V n) (hk : z (.inr k) ≠ 0) :
    ∃ q r : Local.Port V, q.2.2.2 = p.start k ∧ r.2.2.2 = p.stop k ∧
      0 < (D.p k.1).arrive q k.2 ∧ 0 < (D.p k.1).depart r k.2 := by
  have ht := Gates.labels (A := D.gates) hz k
  have ho := (hz.nn _).lt_of_ne (Ne.symm hk)
  obtain ⟨a,ha,ha',_⟩ := used_label _ (fun e => hz.integral (.inl e))
    (ht.2.1.trans_le ht.2.2.2) (ho.trans_eq ht.2.1.symm)
  obtain ⟨d,hd,hd',_⟩ := used_label _ (fun e => hz.integral (.inl e))
    (ht.2.2.1.trans_le ht.2.2.2) (ho.trans_eq ht.2.2.1.symm)
  rw [p.into a _ ha (ha'.trans_ne one_ne_zero),p.fromGate d _ hd (hd'.trans_ne one_ne_zero)]
  obtain ⟨q,hq,hq'⟩ := right_port (D := D) ha
  obtain ⟨r,hr,hr'⟩ := left_port (D := D) hd
  exact ⟨q,r,hq,hr,hq',hr'⟩

end Ledger

end ATSP.Scaled
