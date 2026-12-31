/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact rational costs in the dynamic program

For k-bit nonnegative inputs, a sum over r arcs has a representation with
positive denominator bounded by 2^(kr) and numerator bounded by 2^((k+1)r).
This applies to every candidate and to each partial sum of its arc list.
-/

@[expose] public section
namespace ATSP.Reduction

variable {V : Type*}

def MatrixSize (c : DirectedMetric V) (k : ℕ) :=
  ∀ i j, (c.cost i j).num.toNat ≤ 2^k ∧ (c.cost i j).den ≤ 2^k

def Encoded (q : ℚ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ a ≤ 2^k ∧ d ≤ 2^k ∧ (d:ℚ)*q = a

variable {c : DirectedMetric V} {k : ℕ}

theorem arc_sum_encoding (h : MatrixSize c k) (es : List (V × V)) :
    ∃ a d : ℕ, 0 < d ∧ a ≤ es.length*2^(k*es.length) ∧ d ≤ 2^(k*es.length) ∧
      (d:ℚ)*toll (fun e => c.cost e.1 e.2) es = a := by
  induction es with
  | nil => exact ⟨0,1,by decide,by simp,by simp,by simp [toll]⟩
  | cons e es ih =>
    obtain ⟨a,d,hd,ha,hb,he⟩ := ih
    let x := c.cost e.1 e.2
    have hu : (x.den:ℚ)*x = x.num.toNat := by
      have hh := (div_eq_iff (by exact_mod_cast x.den_pos.ne' : (x.den:ℚ) ≠ 0)).mp
        x.num_div_den
      rw [mul_comm,← hh]
      exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr (c.nonneg _ _))).symm
    obtain ⟨hn,ht⟩ := h e.1 e.2
    refine ⟨a*x.den+d*x.num.toNat,d*x.den,Nat.mul_pos hd x.den_pos,?_,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ k,pow_add,Nat.succ_mul,← mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul ha ht) (Nat.mul_le_mul hb hn)
    · rw [List.length_cons,Nat.mul_succ k,pow_add]
      exact Nat.mul_le_mul hb ht
    · rw [toll_cons,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,← he,← hu]
      unfold x
      ring

theorem toll_encoded (h : MatrixSize c k) {es : List (V × V)} {r : ℕ} (hr : es.length ≤ r) :
    Encoded (toll (fun e => c.cost e.1 e.2) es) ((k+1)*r) := by
  obtain ⟨a,d,hd,ha,hb,he⟩ := arc_sum_encoding h es
  refine ⟨a,d,hd,ha.trans ?_,hb.trans ?_,he⟩
  · rw [add_mul,one_mul,pow_add,mul_comm (2^(k*r))]
    exact Nat.mul_le_mul (hr.trans Nat.lt_two_pow_self.le)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left k hr))
  · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) hr)

theorem arcs_length (ps : List (Piece V)) : (arcs ps).length ≤ (trace ps).length := by
  have hh (x : V) (l : List V) : (route x l).length = l.length := by
    induction l generalizing x with
    | nil => rfl
    | cons y ys ih => rw [route,List.length_cons,ih,List.length_cons]
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    rw [arcs_cons,List.length_append,trace_cons,List.length_append,hh,Piece.visits,List.length_cons]
    exact Nat.add_le_add (Nat.le_succ _) ih

variable [DecidableEq V] [Fintype V] {sub : Solver V}
    {l : List V} {b n : ℕ} {e : Entry V}

theorem candidate_encoded (hc : MatrixSize c k)
    (h : ∀ U : Finset V, ∀ s : U, Hamiltonian s s (sub U s))
    (hm : e ∈ leaves (embed sub) (states l b) ++ layer (table c (embed sub) (states l b) n)) :
    Encoded (bill c e.walks) ((k+1)*vertexBound (Fintype.card V) b) := by
  rw [bill_toll]
  exact toll_encoded hc ((arcs_length _).trans (candidate_size h hm))

theorem encoding_power (b : ℕ) :
    PowerBound (fun n => (n+1)*vertexBound n b) :=
  (PowerBound.size.add (PowerBound.const 1)).mul (PowerBound.vertices b)

end ATSP.Reduction
