/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnLocal
public import ATSP.Runtime.ReturnDecode
public import ATSP.Path.RegionalBudget
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # Compiling the return tickets and closing the open circuit

The actual costs use only shortest-path distances, the selected middle
walks and the compact price pool. Every positive port is retained as a
distinct label, even when two of them share an internal endpoint.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset Path Path.Rooted Prices
open ATSP.Prices.Compact (Point prices)

variable {V U E : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {vs : List V} {hx : PathFeasible s t x} {R : Finset V} {p : Point V}
    (C : Chain hx R) (P : ReturnPlan hx R) (T : Path.Table x (prices p {s,t}))
    (d : Metrics x) {σ : ℚ}

def flow (σ : ℚ) : Ticket C → ℚ
  | .inl none => σ
  | .inl (some a) => 2 * exitWeight hx a.1.val a.2 - P.y a.1 a.2
  | .inr (.inl a) => P.y a.1 a.2
  | .inr (.inr (.inl a)) => P.y a.1 a.2
  | .inr (.inr (.inr (.inl _))) => 1
  | .inr (.inr (.inr (.inr a))) =>
    (σ - 2) * exitWeight hx a.1.1.val a.1.2 * exitWeight hx (C.next a.1.1).val a.2

theorem flow_eq (σ : ℚ) : flow C P σ = amount C P σ := by
  funext e
  rcases e with (_|a)|a|a|v|a <;> try rfl
  · rw [flow,exitWeight_eq]; rfl
  · rw [flow,exitWeight_eq,exitWeight_eq]; rfl

def arcToll (edge : V → V → ℚ) : Arc V → ℚ
  | (some i,some j) => edge i j
  | _ => 0

def fee (full : ∀ i, i ∈ vs) : Ticket C → ℚ
  | .inl a => arcToll (Sparse.edge p {s,t}) (dep a)
  | .inr (.inl a) => (d a.1.val).cost a.2.val.1 (P.middle a.1).start
  | .inr (.inr (.inl a)) =>
    (d (C.next a.1).val).cost (P.middle (C.next a.1)).stop (C.pair a.1 a.2).val.1
  | .inr (.inr (.inr (.inl v))) =>
    Network.charge (Sparse.edge p {s,t}) (P.middle v).start.val (P.middle v).path
  | .inr (.inr (.inr (.inr a))) => diameter T full (C.next a.1.1).val

theorem fee_eq (full : ∀ i, i ∈ vs) : fee C P T d full = receipt C P T d := by
  funext e
  rcases e with a|a|a|v|a
  · rw [fee,Sparse.edge_eq,receipt]
    rcases dep a with ⟨_|i,_|j⟩ <;> rfl
  · rfl
  · rfl
  · rw [fee,Sparse.edge_eq]; rfl
  · rw [fee,diameter_eq]; rfl

variable [Fintype E] (G : RegionGraph U E hx σ)
    (hr : Representatives x R) (hl : 2 ≤ σ)

/-- Compilation avoids enumerating the ambient space of shore prices. -/
def circuit (full : ∀ i, i ∈ vs) : Network.Circuit (U ⊕ R × Bool) (E ⊕ Ticket C) where
  edge := Sum.elim (fun i => Prod.map Sum.inl Sum.inl (G.edge i))
    (fun j => Prod.map G.bring G.bring (ticket C j))
  low := Sum.elim G.low (fun e => if force C e then 1 else 0)
  high := Sum.elim G.high (fun e => ⌈flow C P σ e⌉)
  toll := Sum.elim G.cost (fee C P T d full)
  mass := Sum.elim G.mass (flow C P σ)
  range := by
    rw [flow_eq]
    exact (G.splice C P T d hr hl).range
  low_nn := (G.splice C P T d hr hl).low_nn
  balanced := by
    rw [flow_eq]
    exact (G.splice C P T d hr hl).balanced

theorem circuit_eq (full : ∀ i, i ∈ vs) :
    circuit C P T d G hr hl full = G.splice C P T d hr hl := by
  simp only [circuit,flow_eq,fee_eq]
  rfl

theorem circuit_cost (full : ∀ i, i ∈ vs) (hy : ∀ A, 0 ≤ prices p {s,t} A) {b : ℚ}
    (hc : ∑ i, G.cost i * G.mass i ≤ insideBill x (prices p {s,t}) σ + b) :
    let N := circuit C P T d G hr hl full
    N.bill N.mass ≤ σ * price (toll (prices p {s,t})) x + returns C T d P σ + b := by
  simp only [circuit_eq]
  rw [Network.Circuit.bill,Fintype.sum_sum_type]
  change (∑ i, G.cost i * G.mass i) + (∑ e, receipt C P T d e * amount C P σ e) ≤ _
  rw [insideBill] at hc
  linarith only [hc,return_bill C P T d hr hy hl]

end ATSP.Runtime.Return
