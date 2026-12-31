/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Policy

/-! # Exact location of arrivals and departures -/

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

namespace Ledger
variable {e : D.E} {g h : Local.G V} {a : D.Label}

theorem head_site (D : Ledger x (fun i => (f i).zone) σ τ) (a : D.Label) (i : Fin n) :
    D.right (a,(Fin.natAdd n i).castSucc) = a.1.2 :=
  ite_eq_right (not_lt.mpr (Nat.le_add_right _ _))

theorem tail_site (D : Ledger x (fun i => (f i).zone) σ τ) (a : D.Label) (i : Fin n) :
    D.right (a,(Fin.castAdd n i.rev).castSucc) = a.1.1 :=
  ite_eq_left i.rev.isLt

theorem received (he : (D.line.wire e).2 = .inr (i,g)) :
    ∃ (a : D.Label) (b : Bool) (h : Local.G V),
      D.chooseGate i b a = some (g,h) ∧
      D.right e = (if b then a.1.2 else a.1.1) ∧
      (b = true → e = (a,input i.castSucc)) := by
  obtain ⟨a,j⟩ := e
  obtain ⟨k,k',eq,ha⟩ := D.line.input he
  change j = _ at eq
  subst j
  cases k using Fin.addCases with
  | left v =>
    let u := v.rev
    have eq : v = u.rev := (Fin.rev_rev v).symm
    rw [eq,D.tail_eq] at ha
    obtain ⟨hi,_,hg⟩ := stamped ha
    change i = u at hi
    subst i
    refine ⟨a,false,k'.2,hg,?_,?_⟩
    · rw [eq,tail_site]; rfl
    · simp
  | right v =>
    rw [D.head_eq] at ha
    obtain ⟨hi,_,hg⟩ := stamped ha
    change i = v at hi
    subst i
    refine ⟨a,true,k'.2,hg,?_,?_⟩
    · rw [head_site]; rfl
    · intro _; rw [in_before]

theorem sent (he : (D.line.wire e).1 = .inr (i,g)) :
    ∃ (a : D.Label) (b : Bool) (h : Local.G V),
      D.chooseGate i b a = some (h,g) ∧
      D.left e = (if b then a.1.2 else a.1.1) ∧
      (b = false → e = (a,output i.castSucc)) := by
  obtain ⟨a,j⟩ := e
  obtain ⟨k,k',eq,ha⟩ := D.line.output he
  change j = _ at eq
  subst j
  cases k using Fin.addCases with
  | left v =>
    let u := v.rev
    have eq : v = u.rev := (Fin.rev_rev v).symm
    rw [eq,D.tail_eq] at ha
    obtain ⟨_,hi,hg⟩ := stamped ha
    change i = u at hi
    subst i
    refine ⟨a,false,k'.2,hg,?_,?_⟩
    · rw [eq]; exact (D.line.site _ _ _).trans (D.tail_site _ _)
    · intro _; rw [eq,out_before]
  | right v =>
    rw [D.head_eq] at ha
    obtain ⟨_,hi,hg⟩ := stamped ha
    change i = v at hi
    subst i
    refine ⟨a,true,k'.2,hg,?_,?_⟩
    · exact (D.line.site _ _ _).trans (D.head_site _ _)
    · simp

theorem head_action (ha : D.chooseGate i true a = some (g,h)) :
    (D.line.wire (a,(Fin.natAdd n i).castSucc)).2 = .inr (i,g) ∧
    (D.line.wire (a,(Fin.natAdd n i).succ)).1 = .inr (i,h) := by
  rw [Line.before,Line.after,Line.tap,Line.tap,D.head_eq,ha]
  exact ⟨rfl,rfl⟩

theorem tail_action (ha : D.chooseGate i false a = some (g,h)) :
    (D.line.wire (a,(Fin.castAdd n i.rev).castSucc)).2 = .inr (i,g) ∧
    (D.line.wire (a,(Fin.castAdd n i.rev).succ)).1 = .inr (i,h) := by
  rw [Line.before,Line.after,Line.tap,Line.tap,D.tail_eq,ha]
  exact ⟨rfl,rfl⟩

end Ledger

end ATSP.Scaled
