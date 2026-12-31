/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Observation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # A potential for one marked block -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled.Observation
open Finset Network Network.Portions Network.Stages Deletion

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {B S M : Finset V} {Y : Prices.Shore B → ℚ}
    {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n} {σ τ : ℚ}
    {D : Ledger x (fun i => (f i).zone) σ τ}

set_option synthInstance.maxSize 512
variable (s : Observation F D M)


def outsideL (i : Fin n) (k : Fin (n+n+1)) :=
  k ≤ output i.castSucc ∨ input i.castSucc < k

def outsideR (i : Fin n) (k : Fin (n+n+1)) :=
  k < output i.castSucc ∨ input i.castSucc ≤ k

theorem same_side (i : Fin n) (k : Fin (n+n)) :
    outsideL i k.succ ↔ outsideR i k.castSucc := by
  unfold outsideL outsideR
  simp only [Fin.le_def,Fin.lt_def,Fin.val_succ,Fin.val_castSucc]
  omega

theorem nested (F : Control f S) {u v : V} (h : i ≤ j) (hu : u ∈ (f j).zone) (hv : v ∈ (f j).zone) :
    u ∈ (f i).zone ↔ v ∈ (f i).zone := by
  rcases h.eq_or_lt with rfl|h
  · exact iff_of_true hu hv
  have hh := (f i).block.later (f j).block.toCell
    ((f i).progress.1.trans (F.schedule.order h))
  exact ⟨fun hm => hh (not_disjoint_iff.mpr ⟨_,hm,hu⟩) hv,
    fun hm => hh (not_disjoint_iff.mpr ⟨_,hm,hv⟩) hu⟩

theorem marked_pair {g : Key V n} {e d : D.E} (hg : i ≤ g.1)
    (he : (D.line.wire e).2 = .inr g) (hd : (D.line.wire d).1 = .inr g)
    (hr : s.r e ≠ 0) (hl : s.l d ≠ 0) :
    D.right e ∈ (f i).zone ∩ M ↔ D.left d ∈ (f i).zone ∩ M := by
  obtain ⟨_,hw,_,hc⟩ := s.joined g e d he hd hr hl
  rw [mem_inter,mem_inter]
  exact and_congr (nested F hg hw.start hw.stop) (hc _ (List.mem_of_getLast? hw.last))

def markedGate (i : Fin n) (g : Key V n) : Prop :=
  i ≤ g.1 ∧ ∃ e, (D.line.wire e).2 = .inr g ∧ s.r e ≠ 0 ∧
    D.right e ∈ (f i).zone ∩ M

theorem marked_depart {g : Key V n} {d : D.E}
    (hd : (D.line.wire d).1 = .inr g) (hl : s.l d ≠ 0) :
    s.markedGate i g ↔ i ≤ g.1 ∧ D.left d ∈ (f i).zone ∩ M := by
  constructor
  · rintro ⟨hg,e,he,hr,hm⟩
    exact ⟨hg,(s.marked_pair hg he hd hr hl).mp hm⟩
  · rintro ⟨hg,hm⟩
    obtain ⟨e,he,hr⟩ := s.incoming g (s.departed _ _ hd hl)
    exact ⟨hg,e,he,hr,(s.marked_pair hg he hd hr hl).mpr hm⟩

theorem marked_enter {g : Key V n} {e : D.E}
    (he : (D.line.wire e).2 = .inr g) (hr : s.r e ≠ 0) :
    s.markedGate i g ↔ i ≤ g.1 ∧ D.right e ∈ (f i).zone ∩ M := by
  obtain ⟨d,hd,hl⟩ := s.outgoing g (s.entered _ _ he hr)
  rw [s.marked_depart hd hl]
  exact ⟨fun h => ⟨h.1,(s.marked_pair h.1 he hd hr hl).mpr h.2⟩,
    fun h => ⟨h.1,(s.marked_pair h.1 he hd hr hl).mp h.2⟩⟩

def markPort (i : Fin n) : D.port → Prop :=
  Sum.elim (fun p => (Sum.elim (fun _ => True) (fun d => outsideR i d.2.castSucc) p) ∧
    D.line.base (Layout.center n) p ∈ (f i).zone ∩ M) (s.markedGate i)

theorem gate_depth {a : D.Label} {k : Fin (n+n)} {g g' : Key V n}
    (h : D.line.action a k = some (g,g')) :
    (i ≤ g.1 ↔ outsideR i k.castSucc) ∧ (i ≤ g'.1 ↔ outsideR i k.castSucc) := by
  cases k using Fin.addCases with
  | left v =>
    let j := v.rev
    have hv : v = j.rev := (Fin.rev_rev v).symm
    rw [hv,D.tail_eq] at h
    obtain ⟨hg,hg',_⟩ := Ledger.stamped h
    rw [hg,hg',hv]
    simp only [outsideR,input,output,Fin.le_def,Fin.lt_def,Fin.val_castSucc,
      Fin.val_castAdd,Fin.val_rev]
    omega
  | right v =>
    rw [D.head_eq] at h
    obtain ⟨hg,hg',_⟩ := Ledger.stamped h
    rw [hg,hg']
    simp only [outsideR,input,output,Fin.le_def,Fin.lt_def,Fin.val_castSucc,Fin.val_natAdd]
    omega

theorem port_left {e : D.E} (h : s.l e ≠ 0) :
    s.markPort i (D.line.wire e).1 ↔ outsideL i e.2 ∧ D.left e ∈ (f i).zone ∩ M := by
  obtain ⟨a,k⟩ := e
  cases k using Fin.cases with
  | zero =>
    rw [Line.start]
    change (True ∧ a.1.1 ∈ (f i).zone ∩ M) ↔ _
    have hz : outsideL i 0 := Or.inl (Fin.zero_le _)
    simp only [Ledger.left,Line.left,Fin.zero_le,↓reduceIte,hz,true_and]
    rfl
  | succ k =>
    rw [same_side]
    cases ha : D.line.action a k with
    | none =>
      rw [Line.after,Line.tap,ha]
      change (outsideR i k.castSucc ∧ D.right (a,k.castSucc) ∈ (f i).zone ∩ M) ↔ _
      rw [Ledger.left,Line.site]
    | some p =>
      have he : (D.line.wire (a,k.succ)).1 = .inr p.2 := by rw [Line.after,Line.tap,ha]; rfl
      rw [he]
      exact (s.marked_depart (i := i) he h).trans (and_congr (gate_depth ha).2 Iff.rfl)

theorem port_right {e : D.E} (h : s.r e ≠ 0) :
    s.markPort i (D.line.wire e).2 ↔ outsideR i e.2 ∧ D.right e ∈ (f i).zone ∩ M := by
  obtain ⟨a,k⟩ := e
  cases k using Fin.lastCases with
  | last =>
    rw [Line.stop]
    change (True ∧ a.1.2 ∈ (f i).zone ∩ M) ↔ _
    have hz : outsideR i (Fin.last (n+n)) := Or.inr (Fin.le_last _)
    simp only [Ledger.right,Line.right,not_lt.mpr (Fin.le_last _),↓reduceIte,hz,true_and]
    rfl
  | cast k =>
    cases ha : D.line.action a k with
    | none =>
      rw [Line.before,Line.tap,ha]
      rfl
    | some p =>
      have he : (D.line.wire (a,k.castSucc)).2 = .inr p.1 := by rw [Line.before,Line.tap,ha]; rfl
      rw [he]
      exact (s.marked_enter (i := i) he h).trans (and_congr (gate_depth ha).1 Iff.rfl)

end ATSP.Scaled.Observation
