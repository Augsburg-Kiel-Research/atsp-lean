/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompileBits
public import ATSP.Runtime.FlowSolver

/-! # Resource bounds for the compiled circulation

The stage count is bounded by the number of vertices. The same three
polynomials then control the machine word width, instruction count and
encoded output length for all instances with the specified heights and
tariffs. These budgets cover the solver after compilation.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.Compile
open Scaled Network Placement Prices.Compact
open ATSP.Runtime.Compact (Bits)
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow Cslib.Encoding Cslib.WordRAM

universe u

def instructions (v m k d h : ℕ) :=
  Flow.instructionBound (Dimensions.vertices v + Dimensions.arcs v) (Dimensions.arcs v)
    (width v m k d h)

def wordWidth (v m k d h : ℕ) :=
  Flow.machineWidth (Dimensions.vertices v + Dimensions.arcs v) (Dimensions.arcs v)
    (width v m k d h)

def outputBound (v m k d h : ℕ) :=
  Flow.outputBound (Dimensions.vertices v + Dimensions.arcs v) (Dimensions.arcs v)
    (width v m k d h)

variable {V : Type u} [DecidableEq V] [Fintype V] {n k h d m : ℕ} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ} {p : Point V} {a : Fin n → Tariff V}
    (vs : List V) (full : ∀ i, i ∈ vs) (D : Ledger x T σ τ) (B : Finset V)

theorem arcs_le (hn : n ≤ Fintype.card V) :
    Fintype.card (Arc (ordered vs full D)) ≤ Dimensions.arcs (Fintype.card V) := by
  unfold Arc
  rw [Fintype.card_sum]
  exact Nat.add_le_add (Dimensions.links _ hn) (Dimensions.keys hn)

theorem executes (hn : n ≤ Fintype.card V) (hx : ∀ e, x e ≤ (m : ℚ)) (hs : σ ≤ (k : ℚ))
    (hp : ∀ t v, Bits (p.height t v) d) (ha : TariffBits a h) :
    let v := Fintype.card V
    let I := matrix vs full D B p a
    let C := circuit vs full D p B a
    let idx := Ordered.index vs full D
    ∃ b ≤ wordWidth v m k d h, ∃ t ≤ instructions v m k d h,
      ExecutesList b program (.init I.encode) I.answerWords t ∧
      (encList encNat I.answerWords).length ≤ outputBound v m k d h ∧
      Flow.Optimal C (Flow.restore C idx I.answerWords) := by
  have fit := circuit_bits vs full D B hx hs hp ha
  have sites := Ordered.size_le vs full D hn
  have arcs := arcs_le vs full D hn
  obtain ⟨t,ht,run,ok⟩ := Flow.executes _ (Ordered.index vs full D) fit
  refine ⟨_,?_,t,ht.trans ?_,run,(Flow.solver_output_bound _ (Ordered.index vs full D)
    fit).trans ?_,ok⟩
  · unfold wordWidth Flow.machineWidth Flow.overhead Flow.wordBits
    gcongr
  · unfold instructions Flow.instructionBound
    gcongr
  · unfold outputBound Flow.outputBound Flow.machineWidth Flow.overhead Flow.wordBits
    gcongr

/-- A single deterministic binary machine suffices for all compact tables.
Its input and output are the solver's binary encodings. -/
theorem binary_solver :
    ∃ (q ct dt cs ds : ℕ) (S : Type) (_ : Finite S) (M : Turing.MultiTapeTM q Bool S),
      ∀ (V : Type u) [DecidableEq V] [Fintype V] {n k h d m : ℕ} {x : Amount V}
          {T : Fin n → Finset V} {σ τ : ℚ} {p : Point V} {a : Fin n → Tariff V}
          (vs : List V) (full : ∀ i, i ∈ vs) (D : Ledger x T σ τ) (B : Finset V),
        n ≤ Fintype.card V → (∀ e, x e ≤ (m : ℚ)) → σ ≤ (k : ℚ) →
        (∀ t v, Bits (p.height t v) d) → TariffBits a h →
        let L := inputBound (Fintype.card V) m k d h
        let I := matrix vs full D B p a
        let C := circuit vs full D p B a
        M.ComputesInTimeAndSpace (encCostFlowInstance I) (encList encNat I.answerWords)
          (ct * (L+1)^dt) (cs * (L+1)^ds) ∧
        Flow.Optimal C (Flow.restore C (Ordered.index vs full D) I.answerWords) := by
  obtain ⟨t,s,ht,hs,q,S,hS,M,hM⟩ := Flow.solver_poly.exists_bounds
  obtain ⟨ct,dt,hct⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  obtain ⟨cs,ds,hcs⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  refine ⟨q,ct,dt,cs,ds,S,hS,M,?_⟩
  intro V _ _ n k h d m x T σ τ p a vs full D B hn hx hσ hp ha
  have hw := hM (matrix vs full D B p a)
  have he := Nat.succ_le_succ (input_length vs full D B hn hx hσ hp ha)
  exact ⟨⟨hw.1,hw.2.1.mono ((hct _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he dt))),
      hw.2.2.mono ((hcs _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he ds)))⟩,
    (Flow.solver_answer (circuit vs full D p B a) (Ordered.index vs full D)).2.2⟩

end ATSP.Runtime.Compile
