/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Execution

/-!
# Polynomial bounds for every fixed pair of approximation parameters

The bounds concern oracle slots, generated records, scans and stored
vertices. The tour solver has its own cost. No uniformity in the inverse
tolerance or bound on the bit complexity of the oracle is presumed.
-/

@[expose] public section
namespace ATSP.Reduction

def PowerBound (f : ℕ → ℕ) : Prop := ∃ k : ℕ, ∀ n, f n ≤ (n+2)^k

namespace PowerBound

variable {f g : ℕ → ℕ}

theorem size : PowerBound (fun n => n) :=
  ⟨1,fun n => by rw [pow_one]; exact Nat.le_add_right _ _⟩

theorem const (a : ℕ) : PowerBound (fun _ => a) :=
  ⟨a,fun n => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem smaller (h : PowerBound f) (hle : ∀ n, g n ≤ f n) : PowerBound g := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun n => (hle n).trans (hk n)⟩

theorem mul (hf : PowerBound f) (hg : PowerBound g) : PowerBound (fun n => f n*g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun n => by rw [pow_add]; exact Nat.mul_le_mul (ha n) (hb n)⟩

theorem add (hf : PowerBound f) (hg : PowerBound g) : PowerBound (fun n => f n+g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨max a b+1,fun n => ?_⟩
  have hh := Nat.add_le_add
    ((ha n).trans (Nat.pow_le_pow_right (by omega) (le_max_left a b)))
    ((hb n).trans (Nat.pow_le_pow_right (by omega) (le_max_right a b)))
  rw [← two_mul] at hh
  rw [pow_succ']
  exact hh.trans (Nat.mul_le_mul_right _ (by omega))

theorem pow (hf : PowerBound f) (k : ℕ) : PowerBound (fun n => (f n)^k) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a*k,fun n => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha n) _⟩

theorem profiles (h : PowerBound f) (b : ℕ) :
    PowerBound (fun n => profileBound (f n) b) :=
  ((((h.add (const 1)).pow 2).add (const 1)).pow b).mul (((h.pow 2).add (const 1)).pow b)

theorem records (h : PowerBound f) (b : ℕ) :
    PowerBound (fun n => recordBound (f n) b) :=
  (h.profiles b).add (((h.profiles b).pow 2).mul (const (spliceBound b)))

theorem scans (h : PowerBound f) (b : ℕ) : PowerBound (fun n => scanBound (f n) b) :=
  ((h.profiles b).add (h.records b)).add ((h.profiles b).mul (h.records b))

theorem step (b : ℕ) : PowerBound (fun n => stepBound n b) :=
  ((size.add (const 1)).mul ((size.add (const 2)).scans b)).add ((size.add (const 2)).profiles b)

theorem vertices (b : ℕ) : PowerBound (fun n => vertexBound n b) :=
  (((size.add (const (2*b))).add (const 1)).add
    ((const 2).mul ((const b).mul (size.add (const 2))))).smaller
      (fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

theorem iterations : PowerBound rounds :=
  (size.add (const 2)).smaller (fun n => Nat.add_le_add_right (Nat.log2_le_self n) 2)

theorem run (α ε : ℚ) : PowerBound (runBound α ε) :=
  (size.pow 2).add (iterations.mul (step (pathWidth α ε)))

end PowerBound

universe u

theorem polynomial_execution (α ε : ℚ) (ha : 1 ≤ α) (he : 0 < ε) :
    ∃ k : ℕ, ∀ {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} (c : DirectedMetric V)
      (sub : Solver V) (s t : V) (v : Fin n → V),
      s ≠ t → SubtourLP c α sub → Function.Surjective v →
      Guarantee c s t (α+ε) (execution c sub α ε s t v).1 ∧
        (execution c sub α ε s t v).2 ≤ (Fintype.card V+2)^k := by
  obtain ⟨k,hk⟩ := PowerBound.run α ε
  refine ⟨k,?_⟩
  intro V _ _ n c sub s t v hs ho hv
  obtain ⟨h₁,h₂⟩ := execution_spec hs ha he ho hv
  exact ⟨h₁,h₂.trans (hk _)⟩

end ATSP.Reduction
