/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Tile
public import ATSP.Local.Capacity
public import ATSP.Network.Depth
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

/-! # One polynomial collection of labels for all choices at a scale -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Network.Portions Network.Stages Deletion

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ}

/-- Use the zero split for a stopped node. All its selections are on
the final part of the unscaled label. -/
structure Ledger (x : Amount V) (T : Fin n → Finset V) (σ τ : ℚ) where
  feasible : TourFeasible x
  pos : 0 < σ
  unit : σ * τ = 1
  φ : Fin n → Amount V
  split : ∀ i e, 0 ≤ φ i e ∧ φ i e ≤ x e
  p : ∀ i, Local.Plan (Local.capacity x (φ i) (T i)) τ
  /-- All structural lemmas work for any partition of each mass interval. -/
  pair : ∀ i q b, Pairing (p i) q b

abbrev Key (V : Type u) (n : ℕ) := Fin n × Local.G V

def portAt (b l : Bool) (e : V × V) : Local.Port V := (b,l,if b then e else e.swap)

def tag (i : Fin n) (a : Action (Local.G V)) : Action (Key V n) :=
  a.map (fun p => ((i,p.1),(i,p.2)))

namespace Ledger
variable (D : Ledger x T σ τ)

theorem space (i : Fin n) (b : Bool) (e : V × V) :
    (D.p i).selected (portAt b true e) + (D.p i).selected (portAt b false e) ≤ x e := by
  refine (add_le_add ((D.p i).space _) ((D.p i).space _)).trans ?_
  unfold portAt
  rw [Local.capacity_add]
  cases b <;> simp [Local.capacity,Prices.enters] <;> split <;> simp [D.feasible.nonneg]

def marks (i : Fin n) (b : Bool) (e : V × V) :=
  Tile.points (D.p i) (D.pair i) (portAt b true e) (portAt b false e) (x e)

def positions : Finset ℚ :=
  insert 0 ((univ.image x) ∪ univ.biUnion
    fun t : Fin n × Bool × V × V => D.marks t.1 t.2.1 t.2.2)

theorem zero : 0 ∈ D.positions := mem_insert_self _ _
theorem full (e : V × V) : x e ∈ D.positions :=
  mem_insert_of_mem (mem_union_left _ (mem_image_of_mem x (mem_univ e)))

theorem sub (i : Fin n) (b : Bool) (e : V × V) : D.marks i b e ⊆ D.positions :=
  fun _ h => mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨(i,b,e),mem_univ _,h⟩))

theorem size :
    D.positions.card ≤ (Fintype.card V * Fintype.card V +
      n * (2 * (Fintype.card V * Fintype.card V)) * (2 * (2 * Fintype.card (Local.G V) + 1))) + 1 := by
  let m := 2 * (2 * Fintype.card (Local.G V) + 1)
  have he : ∑ t : Fin n × Bool × V × V, (D.marks t.1 t.2.1 t.2.2).card ≤
      ∑ _t : Fin n × Bool × V × V, m := sum_le_sum fun _ _ => Tile.size _ _ _ _ _
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans ?_) ((card_biUnion_le.trans he).trans ?_))) _)
  · simp
  · simp [m,Fintype.card_prod]

abbrev Label := Packet V D.positions
abbrev E := Link D.Label (n+n)

def chooseGate (i : Fin n) (b : Bool) (a : D.Label) :=
  Tile.act (D.p i) (D.pair i) (portAt b true a.1) (portAt b false a.1) (x a.1) a.2

def line : Line V D.Label (Key V n) (n+n) where
  arc := Prod.fst
  amount a := σ * portion D.positions x a
  action a := Fin.addCases (fun j => tag j.rev (D.chooseGate j.rev false a))
    (fun i => tag i (D.chooseGate i true a))

theorem head_eq (i : Fin n) (a : D.Label) :
    D.line.action a (Fin.natAdd n i) = tag i (D.chooseGate i true a) := by
  simp only [line,Fin.addCases_right]

theorem tail_eq (i : Fin n) (a : D.Label) :
    D.line.action a (Fin.castAdd n i.rev) = tag i (D.chooseGate i false a) := by
  simp only [line,Fin.addCases_left,Fin.rev_rev]

end Ledger

end ATSP.Scaled
