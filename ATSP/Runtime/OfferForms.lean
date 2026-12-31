/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OfferRows
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Explicit coefficients of the local tariff inequalities

The charge of an arrival includes its share of the central charge
of the gate. Each matrix entry uses only the flags and labels of its
own column, in addition to the tariff and input data.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.OfferLP
open Finset Matrix Local Scaled

variable {V : Type} [DecidableEq V] [Fintype V]

def port (b : Bool) (q : Port V) (j : Col V) : ℚ :=
  if j.1 = b ∧ j.2.1 = q then 1 else 0

def gate (b : Bool) (g : G V) (j : Col V) : ℚ :=
  if j.1 = b ∧ j.2.2 = g then 1 else 0

def stock (m : Mode V) (j : Col V) : ℚ :=
  match m with
  | .low b _ _ =>
    if j.1 = true ∧ j.2.1.1 = b ∧ j.2.1.2.1 = true then 1 else 0
  | _ => 0

def bill (z : Input V) (j : Col V) : ℚ :=
  if j.1 then z.σ * z.a.enter j.2.1.2.2.2 j.2.2 + z.a.central j.2.2 * z.σ
  else z.σ * z.a.leave j.2.1.2.2.2 j.2.2

variable (u : Col V → ℚ)

theorem port_dot (b : Bool) (q : Port V) : port b q ⬝ᵥ u = portSum u b q := by
  rw [dotProduct,Fintype.sum_prod_type,sum_eq_single_of_mem b (mem_univ b)]
  · rw [Fintype.sum_prod_type,sum_eq_single_of_mem q (mem_univ q)]
    · simp [port,portSum]
    · intro r _ ne
      simp [port,ne]
  · intro c _ ne
    simp [port,ne]

theorem gate_dot (b : Bool) (g : G V) : gate b g ⬝ᵥ u = gateSum u b g := by
  rw [dotProduct,Fintype.sum_prod_type,sum_eq_single_of_mem b (mem_univ b)]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_eq_single_of_mem g (mem_univ g)]
    · simp [gate]
    · intro t _ ne
      simp [gate,ne]
  · intro c _ ne
    simp [gate,ne]

omit [DecidableEq V] in
theorem stock_dot (m : Mode V) : stock m ⬝ᵥ u = m.mass (portSum u true) := by
  cases m with
  | high => simp [stock,dotProduct,Mode.mass]
  | stopped => simp [stock,dotProduct,Mode.mass]
  | low b d f =>
    rw [dotProduct,Fintype.sum_prod_type,sum_eq_single_of_mem true (mem_univ true)]
    · rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_eq_single_of_mem b (mem_univ b)]
      · rw [Fintype.sum_prod_type,sum_eq_single_of_mem true (mem_univ true)]
        · simp [stock,Mode.mass,portSum]
        · intro c _ ne
          simp [stock,ne]
      · intro c _ ne
        simp [stock,ne]
    · intro c _ ne
      simp [stock,ne]

omit [DecidableEq V] in
theorem bill_dot (z : Input V) : bill z ⬝ᵥ u = z.invoice u := by
  rw [dotProduct,Fintype.sum_prod_type,Fintype.sum_bool]
  conv_lhs => lhs; rw [Fintype.sum_prod_type]
  conv_lhs => rhs; rw [Fintype.sum_prod_type]
  simp only [bill,Bool.false_eq_true,ite_true,ite_false,add_mul,sum_add_distrib,Input.invoice]
  rw [add_right_comm]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·) <;> refine sum_congr rfl fun q _ => sum_congr rfl fun g _ => ?_ <;> ring
  · rw [sum_comm]
    simp only [gateSum,mul_sum,mul_assoc]

abbrev Form (V : Type) := (Col V → ℚ) × ℚ

def Holds (w : Form V) (u : Col V → ℚ) := w.1 ⬝ᵥ u ≤ w.2

/-- Two bounds on the arriving total and both directions of conservation. -/
def box (l h : ℚ) (a d : Col V → ℚ) : Bool × Bool → Form V
  | (false,false) => (-a,-l)
  | (false,true) => (a,h)
  | (true,false) => (a-d,0)
  | (true,true) => (d-a,0)

def pair (v : Col V → ℚ) (b : ℚ) (pos : Bool) : Form V :=
  if pos then (v,b) else (-v,-b)

omit [DecidableEq V] in
theorem box_iff (l h : ℚ) (a d : Col V → ℚ) :
    (∀ i, Holds (box l h a d i) u) ↔ Bounds l h (a ⬝ᵥ u) (d ⬝ᵥ u) := by
  have one : Holds (box l h a d (false,false)) u ↔ l ≤ a ⬝ᵥ u := by
    simp [Holds,box,neg_dotProduct]
  have two : Holds (box l h a d (true,false)) u ↔ a ⬝ᵥ u ≤ d ⬝ᵥ u := by
    simp [Holds,box,sub_dotProduct]
  have three : Holds (box l h a d (true,true)) u ↔ d ⬝ᵥ u ≤ a ⬝ᵥ u := by
    simp [Holds,box,sub_dotProduct]
  constructor
  · exact fun f => ⟨one.mp (f _),f (false,true),le_antisymm (two.mp (f _)) (three.mp (f _))⟩
  · rintro ⟨lo,hi,eq⟩ ⟨(_|_),(_|_)⟩
    · exact one.mpr lo
    · exact hi
    · exact two.mpr eq.le
    · exact three.mpr eq.ge

omit [DecidableEq V] in
theorem pair_iff (v : Col V → ℚ) (b : ℚ) :
    (∀ pos, Holds (pair v b pos) u) ↔ v ⬝ᵥ u = b := by
  have one : Holds (pair v b false) u ↔ b ≤ v ⬝ᵥ u := by simp [Holds,pair,neg_dotProduct]
  constructor
  · exact fun h => le_antisymm (h true) (one.mp (h false))
  · rintro h (_|_)
    · exact one.mpr h.ge
    · exact h.le

end ATSP.Runtime.OfferLP
