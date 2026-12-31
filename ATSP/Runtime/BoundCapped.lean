/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CapSolver
public import ATSP.Runtime.Optimize
public import ATSP.Runtime.BoundEquality
import Mathlib.Tactic.Ring

/-! # Capped initial program in free variables

The last block has one upper bound for each original arc. The paired
equality rows and the nonnegativity rows also cover auxiliary columns.
The objective changes sign so that the maximization solver applies.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

@[expose] public section
namespace ATSP.Runtime.Bound.Capped
open Matrix Finset
open ATSP.Runtime.Compact (Col Bits initial project)

abbrev Row (V : Type*) :=
  (Compact.Row V ⊕ Compact.Row V ⊕ Col V) ⊕ (V × V)

def rows (n : ℕ) := 4*n^3 + 10*n^2 + 2*n
def columns (n : ℕ) := 2*n^3 + 3*n^2

theorem size (V : Type*) [Fintype V] :
    Fintype.card (Row V) = rows (Fintype.card V) ∧
    Fintype.card (Col V) = columns (Fintype.card V) := by
  refine ⟨?_,(Compact.size V).2⟩
  simp only [Row,Fintype.card_sum,(Compact.size V).1,(Compact.size V).2,Fintype.card_prod,rows]
  ring

variable {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset V} {b : V → ℚ} {c : DirectedMetric V} {k : ℕ}

def matrix (B : Finset V) (b : V → ℚ) : Matrix (Row V) (Col V) ℚ :=
  Matrix.of <| Sum.elim (fun i => stack (initial B b).matrix i)
    (fun e => Pi.single (Compact.arc e) 1)

def rhs (B : Finset V) (b : V → ℚ) : Row V → ℚ :=
  Sum.elim (right (initial B b).rhs (Col V)) (fun _ => Capacity.cap (Fintype.card V))

def objective (c : DirectedMetric V) : Col V → ℚ := -Compact.objective c

theorem feasible (B : Finset V) (b : V → ℚ) (z : Col V → ℚ) :
    matrix B b *ᵥ z ≤ rhs B b ↔ Capacity.Box B b z := by
  constructor
  · intro h
    refine ⟨stack_iff.mp (fun i => h (.inl i)),fun e => ?_⟩
    have hh : Pi.single (Compact.arc e) (1:ℚ) ⬝ᵥ z ≤ (Capacity.cap (Fintype.card V) : ℚ) :=
      h (.inr e)
    rw [single_dotProduct,one_mul] at hh
    exact hh
  · rintro ⟨hz,hc⟩ (i|e)
    · exact (stack_iff.mpr hz) i
    · change Pi.single (Compact.arc e) (1:ℚ) ⬝ᵥ z ≤ (Capacity.cap (Fintype.card V) : ℚ)
      rw [single_dotProduct,one_mul]
      exact hc e

theorem optimal (B : Finset V) (b : V → ℚ) (c : DirectedMetric V) (z : Col V → ℚ) :
    Optimality.Optimal (matrix B b) (rhs B b) (objective c) z ↔ Capacity.Minimum B b c z := by
  simp only [Optimality.Optimal,feasible,objective,neg_dotProduct,neg_le_neg_iff,Capacity.Minimum]

theorem attained (hb : ∀ i, -1 ≤ b i) (h : ∃ z, Compact.Optimal (initial B b) c z) :
    ∃ z, Optimality.Optimal (matrix B b) (rhs B b) (objective c) z := by
  obtain ⟨z,hz⟩ := (Capacity.cap_solver hb h).1
  exact ⟨z,(optimal _ _ _ _).mpr hz⟩

theorem tour (c : DirectedMetric V) (r : V) :
    ∃ z, Optimality.Optimal (matrix {r} 0) (rhs {r} 0) (objective c) z := by
  obtain ⟨z,hz⟩ := (Capacity.tour c r).1
  exact ⟨z,(optimal _ _ _ _).mpr hz⟩

theorem path {s t : V} (c : DirectedMetric V) (hst : s ≠ t) :
    ∃ z, Optimality.Optimal (matrix {s,t} (Prices.terminals s t))
      (rhs {s,t} (Prices.terminals s t)) (objective c) z := by
  obtain ⟨z,hz⟩ := (Capacity.path c hst).1
  exact ⟨z,(optimal _ _ _ _).mpr hz⟩

/-- The extra optimality rows yield exactly the original capped minima. -/
theorem projection (B : Finset V) (b : V → ℚ) (c : DirectedMetric V) (z : Col V → ℚ) :
    (∃ w, Optimality.matrix (matrix B b) (rhs B b) (objective c) *ᵥ w ≤
      Optimality.rhs (rhs B b) (objective c) ∧ Optimality.primal w = z) ↔
      Capacity.Minimum B b c z :=
  (Optimality.projection _ _ _ _).trans (optimal _ _ _ _)

theorem matrix_bits (B : Finset V) (b : V → ℚ) (r : Row V) (j : Col V) :
    Bits (matrix B b r j) 0 := by
  rcases r with i|e
  · exact stack_bits (Compact.matrix_bits _) i j
  · change Bits ((Pi.single (Compact.arc e) 1 : Col V → ℚ) j) 0
    rw [Pi.single_apply]
    exact Bits.ite Bits.one (Bits.zero _)

theorem cap_bits (n : ℕ) : Bits (Capacity.cap n : ℚ) (n+n+1) := by
  unfold Bits Capacity.cap
  rw [Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,pow_succ,pow_add,mul_two]
  have h : n ≤ 2^n := Nat.lt_two_pow_self.le
  have hp := Nat.one_le_pow n 2 (by decide)
  have hl : 1 ≤ 2^n * 2^n := by simpa only [one_mul] using Nat.mul_le_mul hp hp
  constructor
  · exact Nat.add_le_add (Nat.mul_le_mul h h) (by simpa only [one_mul] using Nat.mul_le_mul hp h)
  · exact hl.trans (Nat.le_add_right _ _)

theorem rhs_bits (B : Finset V) (hb : ∀ i, Bits (b i) 0) (r : Row V) :
    Bits (rhs B b r) (Fintype.card V + Fintype.card V + 1) := by
  rcases r with i|e
  · exact (right_bits (J := Col V) (Compact.initial_bits B b hb) i).mono (Nat.zero_le _)
  · exact cap_bits _

omit [Fintype V] [DecidableEq V] in
theorem objective_bits (hc : ∀ i j, Bits (c.cost i j) k) (j : Col V) :
    Bits (objective c j) k :=
  (Compact.objective_bits c hc j).neg

def width (n k : ℕ) := n+n+1+k

theorem bits (B : Finset V) (hb : ∀ i, Bits (b i) 0) (hc : ∀ i j, Bits (c.cost i j) k) :
    let l := width (Fintype.card V) k
    (∀ i j, Bits (matrix B b i j) l) ∧ (∀ i, Bits (rhs B b i) l) ∧
    (∀ j, Bits (objective c j) l) :=
  ⟨fun i j => (matrix_bits B b i j).mono (Nat.zero_le _),
    fun i => (rhs_bits B hb i).mono (Nat.le_add_right _ _),
    fun j => (objective_bits hc j).mono (Nat.le_add_left _ _)⟩

/-- There is a capped optimizer with polynomially bounded coordinates. -/
theorem small (hb : ∀ i, Bits (b i) 0) (h : ∃ z, Capacity.Minimum B b c z) :
    let n := Fintype.card V
    ∃ z, Capacity.Minimum B b c z ∧ Common z (optLength (rows n) (columns n) (n+n+1)) := by
  obtain ⟨z,hz⟩ := h
  have ho := (optimal _ _ _ _).mpr hz
  obtain ⟨u,hu,hm,hc⟩ := maximum (c := objective c)
    (fun i j => (matrix_bits B b i j).mono (Nat.zero_le _)) (rhs_bits B hb) ⟨z,ho.1⟩
    ⟨_,Set.forall_mem_image.mpr ho.2⟩
  rw [(size V).1,(size V).2] at hc
  exact ⟨u,(optimal _ _ _ _).mp ⟨hu,hm⟩,hc⟩

section Runs
variable {U : Type} [DecidableEq U] [Fintype U] [BoxLP.Order U] {A : Finset U} {d : U → ℚ}
    {g : DirectedMetric U} {S : Optimize.Solver}

def solve (S : Optimize.Solver) (A : Finset U) (d : U → ℚ) (g : DirectedMetric U) (k : ℕ) :=
  Optimize.maximum S (matrix A d) (rhs A d) (objective g) (width (Fintype.card U) k)

theorem solve_spec (hS : Optimize.Correct S) (hd : ∀ i, Bits (d i) 0)
    (hg : ∀ i j, Bits (g.cost i j) k)
    (ho : ∃ z, Optimality.Optimal (matrix A d) (rhs A d) (objective g) z) :
    ∃ z, solve S A d g k = some z ∧ Capacity.Minimum A d g z := by
  obtain ⟨ha,hb,hc⟩ := bits A hd hg
  obtain ⟨z,he,hz⟩ := Optimize.maximum_of_optimal hS ha hb hc ho
  exact ⟨z,he,(optimal _ _ _ _).mp hz⟩

theorem solve_tour (hS : Optimize.Correct S) (hg : ∀ i j, Bits (g.cost i j) k) (r : U) :
    ∃ z, solve S {r} 0 g k = some z ∧ Compact.Optimal (Compact.tour r) g z ∧
      ∀ e, project z e ≤ (Capacity.cap (Fintype.card U) : ℚ) := by
  obtain ⟨z,he,hz⟩ := solve_spec hS (fun _ => Bits.zero _) hg (tour g r)
  exact ⟨z,he,(Capacity.tour g r).2 z hz⟩

theorem solve_path (hS : Optimize.Correct S) (hg : ∀ i j, Bits (g.cost i j) k)
    {s t : U} (hst : s ≠ t) :
    ∃ z, solve S {s,t} (Prices.terminals s t) g k = some z ∧
      Compact.Optimal (Compact.path s t) g z ∧
      ∀ e, project z e ≤ (Capacity.cap (Fintype.card U) : ℚ) := by
  have hd (i) : Bits (Prices.terminals s t i) 0 := by
    apply Bits.unit
    unfold Prices.terminals
    split_ifs <;> simp
  obtain ⟨z,he,hz⟩ := solve_spec hS hd hg (path g hst)
  exact ⟨z,he,(Capacity.path g hst).2 z hz⟩

end Runs
end ATSP.Runtime.Bound.Capped
