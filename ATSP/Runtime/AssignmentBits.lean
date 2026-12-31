/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Assignment
public import ATSP.Runtime.AssignmentTourOrder
public import ATSP.Runtime.FlowSolver
public import ATSP.Runtime.MetricTape
import Mathlib.Tactic.GCongr

/-! # Binary and machine bounds for a cycle-cover solve

The two vertex copies and the labelled arcs become a graph of size
at most n² + 3n after subdivision. Every smaller active set inherits
the same bounds from the original metric tape.
-/

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.Assignment
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow Cslib.Encoding Cslib.WordRAM
open ATSP.Runtime.Compact (Bits)

variable {U : Type} [Fintype U] [DecidableEq U] {n k : ℕ}
    (o : BoxLP.Order U) (d : U → U → ℚ) (h : 2 ≤ Fintype.card U)

theorem bits (hd : ∀ i j, Bits (d i j) k) : Flow.Bits (circuit d h) k := by
  have ht (e) : Bits ((circuit d h).toll e) k := by
    rcases e with i|⟨i,j⟩
    · exact Bits.zero _
    · exact hd i j
  refine ⟨?_,fun e => (ht e).1,fun e => (ht e).2⟩
  have hh : 1 ≤ 2^k := Nat.one_le_pow _ 2 (by decide)
  rintro (i|⟨i,j⟩)
  · exact hh
  · by_cases he : i = j <;> simp [circuit,high,he,hh]

def inputLimit (n k : ℕ) := Flow.inputBound (dimension n) (n+n*n) k
def outputLimit (n k : ℕ) := Flow.outputBound (dimension n) (n+n*n) k
def wordLimit (n k : ℕ) := Flow.machineWidth (dimension n) (n+n*n) k
def stepLimit (n k : ℕ) := Flow.instructionBound (dimension n) (n+n*n) k

/-- Resource bounds for the assignment solver, with both its decoded
optimal flow and its equality to the flow used for the cycle cover. -/
theorem executes (hn : Fintype.card U ≤ n) (hd : ∀ i j, Bits (d i j) k) :
    let C := circuit d h
    let I := Flow.instanceOf C (index o)
    let z := Flow.restore C (index o) I.answerWords
    (encCostFlowInstance I).length ≤ inputLimit n k ∧
    (encList encNat I.answerWords).length ≤ outputLimit n k ∧
    ∃ b ≤ wordLimit n k, ∃ t ≤ stepLimit n k,
      ExecutesList b program (.init I.encode) I.answerWords t ∧
      z = Flow.solve C (index o) ∧ Flow.Optimal C z := by
  have fit := bits d h hd
  have hc : Fintype.card (U ⊕ U × U) ≤ n+n*n := by
    rw [Fintype.card_sum,Fintype.card_prod]
    exact Nat.add_le_add hn (Nat.mul_le_mul hn hn)
  have he : dimension o.items.length ≤ dimension n := by
    rw [BoxLP.Order.length]
    unfold dimension
    gcongr
  obtain ⟨t,ht,run,ok⟩ := Flow.executes _ (index o) fit
  refine ⟨(fit.input_length (index o)).trans ?_,
    (Flow.solver_output_bound _ (index o) fit).trans ?_,
    _,?_,t,ht.trans ?_,run,(Flow.solver_answer _ (index o)).2.1,ok⟩
  · unfold inputLimit Flow.inputBound Flow.wordBits
    gcongr
  · unfold outputLimit Flow.outputBound Flow.machineWidth Flow.overhead Flow.wordBits
    gcongr
  · unfold wordLimit Flow.machineWidth Flow.overhead Flow.wordBits
    gcongr
  · unfold stepLimit Flow.instructionBound
    gcongr

variable (order : BoxLP.Order (Fin n)) (c : DirectedMetric (Fin n)) (r : Fin n)
    (A : Finset (Fin n)) (ha : 2 ≤ A.card)

def active :=
  circuit (fun i j : A => c.cost i j) (by rwa [Fintype.card_coe])

theorem active_bounds :
    let L := (MetricTape.tour c r).length
    let C := active c A ha
    let p := index (order.restrict A)
    let I := Flow.instanceOf C p
    let z := Flow.restore C p I.answerWords
    (encCostFlowInstance I).length ≤ inputLimit L L ∧
    (encList encNat I.answerWords).length ≤ outputLimit L L ∧
    ∃ b ≤ wordLimit L L, ∃ t ≤ stepLimit L L,
      ExecutesList b program (.init I.encode) I.answerWords t ∧
      z = Flow.solve C p ∧ Flow.Optimal C z := by
  have hh : Fintype.card A ≤ (MetricTape.tour c r).length := by
    rw [Fintype.card_coe]
    exact A.card_le_univ.trans ((Fintype.card_fin n).trans_le (MetricTape.size c r r))
  exact executes (order.restrict A) (fun i j : A => c.cost i j)
    (by rwa [Fintype.card_coe]) hh (fun i j => MetricTape.cost_bits c r r i j)

/-- All active subsets and all graph sizes use the same binary solver.
The machine receives the subdivided assignment instance. Its time and
space bounds are polynomials in the original metric input length. -/
theorem binary_active :
    ∃ (q ct dt cs ds : ℕ) (S : Type) (_ : Finite S) (M : Turing.MultiTapeTM q Bool S),
      ∀ {n : ℕ} (order : BoxLP.Order (Fin n)) (c : DirectedMetric (Fin n)) (r : Fin n)
          (A : Finset (Fin n)) (ha : 2 ≤ A.card),
        let L := (MetricTape.tour c r).length
        let B := inputLimit L L
        let C := active c A ha
        let p := index (order.restrict A)
        let I := Flow.instanceOf C p
        let z := Flow.restore C p I.answerWords
        M.ComputesInTimeAndSpace (encCostFlowInstance I) (encList encNat I.answerWords)
          (ct * (B+1)^dt) (cs * (B+1)^ds) ∧
        z = Flow.solve C p ∧ Flow.Optimal C z := by
  obtain ⟨t,s,ht,hs,q,S,hS,M,hM⟩ := Flow.solver_poly.exists_bounds
  obtain ⟨ct,dt,hct⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  obtain ⟨cs,ds,hcs⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  refine ⟨q,ct,dt,cs,ds,S,hS,M,?_⟩
  intro n order c r A ha
  have hw := hM (Flow.instanceOf (active c A ha) (index (order.restrict A)))
  have he := Nat.succ_le_succ (active_bounds order c r A ha).1
  exact ⟨⟨hw.1,hw.2.1.mono ((hct _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he dt))),
      hw.2.2.mono ((hcs _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he ds)))⟩,
    (Flow.solver_answer (active c A ha) (index (order.restrict A))).2⟩

end ATSP.Runtime.Assignment
