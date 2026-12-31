/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OrderedIndex
public import ATSP.Runtime.FlowEncoding
public import ATSP.Runtime.Wire
import Mathlib.Tactic.GCongr

/-! # Binary input bound for the ordered circulation

A wire pays for at most one original arc and two gate arms. The input
bounds depend on the prices of these pieces, the arc cap and the maximum
scale. The denominators of the fractional splits do not enter the integer
capacities or the cleared costs.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.Ordered
open Network Network.Stages Scaled Placement
open Compact (Bits)
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n k m h : ℕ} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ}
    {c : V → V → ℚ} {a : Fin n → Tariff V}

/-- One bit bound for each of the four kinds of prices. -/
structure PricesFit (c : V → V → ℚ) (a : Fin n → Tariff V) (h : ℕ) : Prop where
  edge : ∀ i j, Bits (c i j) h
  enter : ∀ i v g, Bits ((a i).enter v g) h
  leave : ∀ i v g, Bits ((a i).leave v g) h
  center : ∀ i g, Bits ((a i).central g) h

def width (m k h : ℕ) := (k*m+1) + (h+h+1+h+1)

section
variable (D : Ledger x T σ τ)

theorem fee_bits {f : V → Key V n → ℚ} (hf : ∀ v g, Bits (f v g) h) (o : Bool) (e : D.E) :
    Bits (D.fee o f e) h := by
  have arm (v : V) (p : D.port) : Bits (D.arm f v p) h := by
    rcases p with _|g
    · exact Bits.zero _
    · exact hf v g
  exact Bits.ite (arm _ _) (arm _ _)

theorem toll_bits (hc : PricesFit c a h) (e : Arc D) :
    Bits ((D.program c a).toll e) (h+h+1+h+1) := by
  cases e with
  | inr g => exact (hc.center g.1 g.2).mono (by omega)
  | inl e =>
    have leg : Bits (charge c (D.left e) (D.leg e)) h := by
      unfold Ledger.leg Line.leg
      split
      · rw [charge,charge,add_zero]
        exact hc.edge _ _
      · exact Bits.zero _
    have en (v : V) (g : Key V n) : Bits (Ledger.entry a v g) h := hc.enter g.1 v g.2
    have ex (v : V) (g : Key V n) : Bits (Ledger.exitCost a v g) h := hc.leave g.1 v g.2
    exact (leg.add (fee_bits D en false e)).add (fee_bits D ex true e)

theorem program_bits (hx : ∀ e, x e ≤ (m : ℚ)) (hs : σ ≤ (k : ℚ)) (hc : PricesFit c a h) :
    Flow.Bits (D.program c a) (width m k h) := by
  have ht (e) := (toll_bits D hc e).mono (Nat.le_add_left _ (k*m+1))
  refine ⟨?_,fun e => (ht e).1,fun e => (ht e).2⟩
  intro e
  have upper := program_bound D hx hs c a e
  have range := (D.program c a).range e
  have nn := (D.program c a).low_nn e
  have le : (D.program c a).low e ≤ (D.program c a).high e :=
    by exact_mod_cast range.1.trans range.2
  exact (show ((D.program c a).high e).natAbs ≤ k*m+1 by omega).trans
    ((Nat.le_add_right _ _).trans Nat.lt_two_pow_self.le)

end

variable (vs : List V) (full : ∀ i, i ∈ vs) (D : Ledger x T σ τ)

/-- The circuit and the ordinal indexing use the same explicit order. -/
def compile (c : V → V → ℚ) (a : Fin n → Tariff V) :=
  Flow.instanceOf ((ordered vs full D).program c a) (index vs full D)

def inputBound (v m k h : ℕ) :=
  Flow.inputBound (Dimensions.vertices v + Dimensions.arcs v) (Dimensions.arcs v) (width m k h)

theorem compile_length (hn : n ≤ Fintype.card V) (hx : ∀ e, x e ≤ (m : ℚ))
    (hs : σ ≤ (k : ℚ)) (hc : PricesFit c a h) :
    (encCostFlowInstance (compile vs full D c a)).length ≤ inputBound (Fintype.card V) m k h := by
  refine ((program_bits (ordered vs full D) hx hs hc).input_length (index vs full D)).trans ?_
  have nodes := size_le vs full D hn
  have arcs : Fintype.card (Arc (ordered vs full D)) ≤ Dimensions.arcs (Fintype.card V) := by
    unfold Arc
    rw [Fintype.card_sum]
    exact Nat.add_le_add (Dimensions.links _ hn) (Dimensions.keys hn)
  unfold inputBound Flow.inputBound Flow.wordBits
  gcongr

end ATSP.Runtime.Ordered
