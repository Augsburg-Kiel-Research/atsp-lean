/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnProject
public import ATSP.Runtime.ReturnCircuit
public import ATSP.Runtime.PlacementLedger
public import ATSP.Path.Observe

/-! # Compiling the open regional network and locating its gates

The component test uses positive support reachability. Each split wire
is tested separately at its two ends when locating a gate after rounding.
-/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 450000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset ATSP.Path ATSP.Path.Rooted Prices Network ATSP.Scaled
open ATSP.Prices.Compact (Point)

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {hx : PathFeasible s t x} {R : Finset V} {Y : Shore {s,t} → ℚ}
    {P : ReturnPlan hx R} {σ τ : ℚ}

def crosses (x : Amount V) : Arc V → Bool
  | (some i,some j) => decide (j ∉ region x i)
  | (a,b) => decide (a ≠ b)

theorem crosses_iff (x : Amount V) (a : Arc V) : crosses x a ↔ outer x a := by
  rcases a with ⟨_|i,_|j⟩ <;> simp only [crosses,outer,decide_eq_true_eq,region_eq]

def splitAt (B : Adjusted P Y σ τ) (e : B.E) :=
  decide (e.2 = B.center) && crosses x (B.realArc e)

theorem splitAt_eq (B : Adjusted P Y σ τ) : splitAt B = B.clip.cut := by
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [splitAt,Bool.and_eq_true,decide_eq_true_eq,crosses_iff,B.cut]
  rfl

variable {p : Point V} (B : Adjusted P (Compact.prices p {s,t}) σ τ)

def clipped : Clip V B.routing where
  o := B.o
  cut := splitAt B
  arc := B.realArc
  cost e := if e.2 = B.center ∧ ¬crosses x (B.realArc e) then
    arcToll (Sparse.edge p {s,t}) (B.realArc e) else 0
  gate := Ledger.centerCost B.a

theorem clipped_eq : clipped B = B.clip := by
  have he : arcToll (Sparse.edge p {s,t}) = tollAt (Compact.prices p {s,t}) := by
    funext a
    rw [Sparse.edge_eq]
    rcases a with ⟨_|i,_|j⟩ <;> rfl
  classical
  have hc : (clipped B).cost = B.clip.cost := by
    funext e
    simp only [clipped,Adjusted.clip,he,crosses_iff]
  exact congrArg₂ (fun d c => (⟨B.o,d,B.realArc,c,Ledger.centerCost B.a⟩ : Clip V B.routing))
    (splitAt_eq B) hc

def graph : RegionGraph (Hub V B.U B.G) (Joint B.E B.G) hx σ where
  toPart := { (clipped B).part with cost := (clipped B).billed B.entry B.leaving }
  station := Sum.inr
  flux := by
    rw [clipped_eq]
    exact B.graph.flux

theorem graph_eq : graph B = B.graph := by
  simp only [graph,clipped_eq]
  rfl

section Locate

variable (A : Adjusted P Y σ τ) (z : A.Z) {es : List A.E}

def arrival (es : List A.E) :=
  Runtime.Placement.locate (fun i => (A.line.wire i).2)
    (fun i => if splitAt A i then z (.inr (.inl i)) else z (.inl i))
    (Runtime.Placement.right A.D) none es

def departure (es : List A.E) :=
  Runtime.Placement.locate (fun i => (A.line.wire i).1) (Clip.left z)
    (Runtime.Placement.left A.D) none es

def placement (full : ∀ i, i ∈ es) (hz : A.graph.Free z) : Adjusted.Placement A z where
  free := hz
  a := arrival A z es
  b := departure A z es
  input i g hi ho := by
    unfold arrival
    rw [splitAt_eq]
    have h : A.clip.Free z := hz
    exact Runtime.Placement.locate_for _ _ full (Clip.right_int h)
      ((Clip.right_load h g).trans_le (Clip.one h g)) hi ho
  output i g hi ho := by
    have h : A.clip.Free z := hz
    exact Runtime.Placement.locate_for _ _ full (Clip.left_int h)
      ((Clip.left_load h g).trans_le (Clip.one h g)) hi ho
  witness := by
    obtain ⟨D⟩ := Adjusted.placement (B := A) hz
    exact D.witness

end Locate

end ATSP.Runtime.Return
