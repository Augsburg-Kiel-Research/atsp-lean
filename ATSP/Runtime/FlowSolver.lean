/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlowSource
public import ATSP.Runtime.FlowTour
public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Solver
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Kernel-checked application of the cost-scaling solver -/

@[expose] public section
namespace ATSP.Runtime.Flow
open Finset ATSP.Network

variable {U E : Type*} [Fintype E] (C : Circuit U E)


open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow Cslib.Encoding Cslib.WordRAM

theorem solver_correct : Correct CostFlowInstance.solve := by
  refine ⟨CostFlowInstance.solve_eq_none_iff,?_⟩
  intro I a ha
  obtain ⟨f,he,hm,_⟩ := CostFlowInstance.solve_some_isMinCost ha
  exact ⟨f,he,hm⟩

theorem solver_words (I : CostFlowInstance) :
    words CostFlowInstance.solve I = I.answerWords := by
  rw [words,CostFlowInstance.answerWords]
  cases I.solve <;> rfl

variable [DecidableEq U] {n : ℕ} (p : U ⊕ E ≃ Fin n)

def solve : E → ℚ := run C p CostFlowInstance.solve

variable [Fintype U]

theorem solved : Optimal C (solve C p) := run_optimal C p solver_correct

theorem solve_spec :
    C.Rounding (solve C p) ∧ C.bill (solve C p) ≤ C.bill C.mass :=
  ⟨(solved C p).rounded,(solved C p).bound⟩

theorem solver_answer :
    let w := (instanceOf C p).answerWords
    w.length = n*n+n+1 ∧ restore C p w = solve C p ∧ Optimal C (restore C p w) := by
  rw [← solver_words]
  exact restore_spec C p solver_correct

theorem solver_poly :
    Turing.MultiTapeTM.ComputableInPolyTime CostFlowInstance.answerWords
      encCostFlowInstance (encList encNat) :=
  turingComputableInPolyTime_costScaling

theorem executes {k : ℕ} (h : Bits C k) :
    let I := instanceOf C p
    ∃ steps ≤ instructionBound n (Fintype.card E) k,
      ExecutesList (machineWidth n (Fintype.card E) k) program (.init I.encode)
        I.answerWords steps ∧ Optimal C (restore C p I.answerWords) := by
  obtain ⟨steps,hs,hr⟩ := program_spec _ (h.width_fit p) (h.input_fit p)
  exact ⟨steps,hs.trans (h.time_bound p),hr,(solver_answer C p).2.2⟩

theorem deterministic : program.IsRandFree := isRandFree_program

theorem execute_data {m l : ℕ} (u : U ≃ Fin m) (e : E ≃ Fin l) :
    let I := instanceOf C (numbering u e)
    ∃ steps ≤ instructionBound (m+l) l (inputBits C),
      ExecutesList (machineWidth (m+l) l (inputBits C)) program (.init (compile C u e))
        I.answerWords steps ∧ Optimal C (restore C (numbering u e) I.answerWords) := by
  have hh := executes C (numbering u e) (data_bits C)
  rwa [Fintype.card_congr e,Fintype.card_fin] at hh

variable {V : Type*} [DecidableEq V] [Fintype V] {c : DirectedMetric V} {fixed : ℚ}

/-- The chosen expansion may depend on the solution. For any supplied order
of the true vertices, the indicated executable traversal yields the tour. -/
theorem solver_tour (h : C.Decodes c fixed) :
    let z := solve C p
    ∃ (s : U → V) (w : E → List V) (Z : Finset V), Expansion C c (fixed + C.bill C.mass) z s w Z ∧
      ∀ vertices : List V, (∀ i, i ∈ vertices) → ∀ r : V,
        Hamiltonian r r (tour C z s w vertices r) ∧
        Cslib.Algorithms.Lean.TSP.walkCost c.cost r (tour C z s w vertices r) r ≤
          fixed + C.bill C.mass := by
  obtain ⟨s,w,Z,he⟩ := decoded (solved C p) h
  exact ⟨s,w,Z,he,fun _ hv r => he.spec (solved C p).rounded hv r⟩

theorem solver_output_bound {k : ℕ} (h : Bits C k) :
    (encList encNat (instanceOf C p).answerWords).length ≤ outputBound n (Fintype.card E) k := by
  obtain ⟨_,_,he,_⟩ := executes C p h
  have hh := output_bits (h.input_fit p) he
  rw [(solver_answer C p).1] at hh
  exact hh

/-- One deterministic binary machine, with fixed polynomial time and space
bounds, handles all compiled instances. The input here is the encoded cost
matrix and the output is the encoded list, including the returned potentials.
This does not charge for compiling a circuit or decoding its solution. -/
theorem binary_solver :
    ∃ (q ct dt cs ds : ℕ) (S : Type) (_ : Finite S) (M : Turing.MultiTapeTM q Bool S),
      ∀ (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A]
          (D : Circuit A B) (m l : ℕ) (u : A ≃ Fin m) (a : B ≃ Fin l),
        let N := sourceLength D u a
        let L := inputBound N N N
        let i := numbering u a
        let I := instanceOf D i
        M.ComputesInTimeAndSpace (encCostFlowInstance I) (encList encNat I.answerWords)
          (ct * (L+1)^dt) (cs * (L+1)^ds) ∧ Optimal D (restore D i I.answerWords) := by
  obtain ⟨t,s,ht,hs,q,S,hS,M,hM⟩ := solver_poly.exists_bounds
  obtain ⟨ct,dt,hct⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  obtain ⟨cs,ds,hcs⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  refine ⟨q,ct,dt,cs,ds,S,hS,M,?_⟩
  intro A B _ _ _ D m l u a
  let i := numbering u a
  have hw := hM (instanceOf D i)
  have he := Nat.succ_le_succ (source_bound D u a)
  exact ⟨⟨hw.1,hw.2.1.mono ((hct _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he dt))),
      hw.2.2.mono ((hcs _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he ds)))⟩,
    (solver_answer D i).2.2⟩

end ATSP.Runtime.Flow
