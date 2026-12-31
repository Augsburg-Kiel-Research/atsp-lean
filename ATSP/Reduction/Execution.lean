/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Algorithm
public import ATSP.Reduction.Probes
public import ATSP.Reduction.Storage

/-!
# An instrumented run of the prescribed-path algorithm

The initial count is the number of directed comparisons in the ordering.
Each subsequent count adds the probes defined in `Probes`. The output is
definitionally independent of these counters and agrees with `algorithm`.
-/

@[expose] public section
namespace ATSP.Reduction

variable {V : Type*} [DecidableEq V] [Fintype V]

def logRun (c : DirectedMetric V) (solve : Finset V → V → List V) (b : ℕ)
    (s t : V) (enum : List V) : ℕ → List V × ℕ
  | 0 => tracedOrient c (shortcut s t enum)
  | k+1 =>
    let z := logRun c solve b s t enum k
    let w := logStep c solve b s t z.1
    (w.1,z.2+w.2)

variable {c : DirectedMetric V} {s t : V} {solve : Finset V → V → List V}
    {α δ : ℚ} {b b' : ℕ}

theorem logRun_eq (k : ℕ) (enum : List V) :
    (logRun c solve b s t enum k).1 = (step c solve b s t)^[k] (initial c s t enum) := by
  induction k with
  | zero => exact (tracedOrient_spec c _).1
  | succ k ih => simp only [logRun,logStep_eq,ih,Function.iterate_succ_apply']

theorem logRun_bound {enum : List V} (he : Spans s t enum)
    (h : Improves c s t α δ (step c solve b s t)) (hb : b ≤ b') (k : ℕ) :
    Hamiltonian s t (logRun c solve b s t enum k).1 ∧
      (logRun c solve b s t enum k).2 ≤
        (Fintype.card V)^2 + k*stepBound (Fintype.card V) b' := by
  induction k with
  | zero =>
    refine ⟨by rw [logRun_eq]; exact initial_hamiltonian c he,?_⟩
    have hh := (tracedOrient_spec c (shortcut s t enum)).2
    have hn := (shortcut_spec c he).1.2.1.length_le_card
    rw [logRun,zero_mul,add_zero,pow_two]
    exact le_trans (by omega) (Nat.mul_le_mul hn hn)
  | succ k ih =>
    simp only [logRun,logStep_eq]
    refine ⟨(h _ ih.1).1,?_⟩
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact Nat.add_le_add ih.2 (logStep_bound ih.1 hb)

def pathWidth (α ε : ℚ) := cap (parameter α (delta α (tolerance ε)))

def execution (c : DirectedMetric V) (sub : Solver V) (α ε : ℚ) (s t : V)
    {m : ℕ} (v : Fin m → V) :=
  let d := delta α (tolerance ε)
  let b := limited (parameter α d) (Fintype.card V+2)
  logRun c (embed sub) b s t (List.ofFn v) (rounds (Fintype.card V))

def runBound (α ε : ℚ) (n : ℕ) :=
  n^2 + rounds n*stepBound n (pathWidth α ε)

variable {m : ℕ} {v : Fin m → V} {sub : Solver V} {ε : ℚ}

theorem execution_eq :
    (execution c sub α ε s t v).1 = algorithm c sub α ε s t v :=
  logRun_eq _ _

theorem execution_bound (ha : 1 ≤ α) (he : 0 < ε)
    (ho : TourOracle c α (embed sub)) (hv : Function.Surjective v) :
    (execution c sub α ε s t v).2 ≤ runBound α ε (Fintype.card V) := by
  have hh := tolerance_bounds he
  have hd := (delta_bounds ha hh.1 hh.2.1).1
  have hp := lemma_ten (s := s) (t := t) ha hd ho
  have hb : limited (parameter α (delta α (tolerance ε))) (Fintype.card V+2) ≤
      pathWidth α ε := by
    rw [limited_eq]
    exact min_le_right _ _
  exact (logRun_bound (indexed_spans hv) hp hb _).2

theorem execution_spec (hs : s ≠ t) (ha : 1 ≤ α) (he : 0 < ε)
    (ho : SubtourLP c α sub) (hv : Function.Surjective v) :
    Guarantee c s t (α+ε) (execution c sub α ε s t v).1 ∧
      (execution c sub α ε s t v).2 ≤ runBound α ε (Fintype.card V) := by
  rw [execution_eq]
  exact ⟨algorithm_of_lp hs ha he ho hv,execution_bound ha he (ho.oracle ha) hv⟩

end ATSP.Reduction
