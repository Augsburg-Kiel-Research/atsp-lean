/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OfferForms
import Mathlib.Tactic.Ring

/-! # Exact inequality matrix for one branch of a local offer

There are two rows per coordinate and four per port or gate, followed
by one charge row and the two rows for the reserved mass. In particular
the number and types of rows are independent of the tested branch.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.OfferLP
open Finset Matrix Local Scaled

abbrev Row (V : Type) := Col V ⊕ Col V ⊕ (Port V × Bool × Bool) ⊕
  (G V × Bool × Bool) ⊕ Option Bool

def ports (n : ℕ) := 4*n^2
def gates (n : ℕ) := 3+(ports n)^2
def columns (n : ℕ) := 2*ports n*gates n
def rows (n : ℕ) := 2*columns n + 4*(ports n + gates n) + 3

theorem col_count (V : Type) [Fintype V] :
    Fintype.card (Col V) = columns (Fintype.card V) := by
  simp [Col,G,Port,columns,gates,ports]
  ring

theorem row_count (V : Type) [Fintype V] :
    Fintype.card (Row V) = rows (Fintype.card V) := by
  simp [Row,Col,G,Port,rows,columns,gates,ports]
  ring

namespace Input
variable {V : Type} [DecidableEq V] [Fintype V] (z : Input V)

def row : Row V → Form V
  | .inl j => (-Pi.single j 1,0)
  | .inr (.inl j) => (if z.allowed j then 0 else Pi.single j 1,0)
  | .inr (.inr (.inl (q,i))) =>
      box (z.mode.lower z.cap q) (z.mode.upper z.cap q) (port true q) (port false q) i
  | .inr (.inr (.inr (.inl (g,i)))) =>
      box (z.floor g) z.τ (gate true g) (gate false g) i
  | .inr (.inr (.inr (.inr none))) => (bill z,z.budget)
  | .inr (.inr (.inr (.inr (some b)))) => pair (stock z.mode) z.mode.target b

def matrix : Matrix (Row V) (Col V) ℚ := Matrix.of fun i => (z.row i).1
def rhs : Row V → ℚ := fun i => (z.row i).2

variable (u : Col V → ℚ)

theorem nonneg_iff (j : Col V) :
    Holds (z.row (.inl j)) u ↔ 0 ≤ u j := by
  simp [Holds,row,neg_dotProduct,single_dotProduct]

theorem support_iff (j : Col V) :
    Holds (z.row (.inr (.inl j))) u ↔ (0 < u j → z.allowed j) := by
  by_cases hj : z.allowed j
  · simp [Holds,row,hj,zero_dotProduct]
  · simp [Holds,row,hj,single_dotProduct]

theorem ports_iff (q : Port V) :
    (∀ i, Holds (z.row (.inr (.inr (.inl (q,i))))) u) ↔
      Bounds (z.mode.lower z.cap q) (z.mode.upper z.cap q)
        (portSum u true q) (portSum u false q) := by
  simp only [row,box_iff,port_dot]

theorem gates_iff (g : G V) :
    (∀ i, Holds (z.row (.inr (.inr (.inr (.inl (g,i)))))) u) ↔
      Bounds (z.floor g) z.τ (gateSum u true g) (gateSum u false g) := by
  simp only [row,box_iff,gate_dot]

theorem mass_iff :
    (∀ b, Holds (z.row (.inr (.inr (.inr (.inr (some b)))))) u) ↔
      z.mode.mass (portSum u true) = z.mode.target := by
  simp only [row,pair_iff,stock_dot]

theorem cost_iff :
    Holds (z.row (.inr (.inr (.inr (.inr none))))) u ↔ z.invoice u ≤ z.budget := by
  simp only [row,Holds,bill_dot]

theorem matrix_iff : z.matrix *ᵥ u ≤ z.rhs ↔ z.Rows u := by
  change (∀ i, Holds (z.row i) u) ↔ _
  constructor
  · intro h
    exact ⟨fun j => (z.nonneg_iff u j).mp (h _),fun j => (z.support_iff u j).mp (h _),
      fun q => (z.ports_iff u q).mp (fun _ => h _),
      fun g => (z.gates_iff u g).mp (fun _ => h _),
      (z.mass_iff u).mp (fun _ => h _),(z.cost_iff u).mp (h _)⟩
  · rintro h (j|j|⟨q,i⟩|⟨g,i⟩|(_|b))
    · exact (z.nonneg_iff u j).mpr (h.nn j)
    · exact (z.support_iff u j).mpr (h.support j)
    · exact (z.ports_iff u q).mpr (h.ports q) i
    · exact (z.gates_iff u g).mpr (h.gates g) i
    · exact (z.cost_iff u).mpr h.cost
    · exact (z.mass_iff u).mpr h.mass b

theorem projection :
    z.matrix *ᵥ u ≤ z.rhs ↔ ∃ p, z.Fits p ∧ vector p = u :=
  (z.matrix_iff u).trans (z.rows_iff u)

theorem feasible :
    (∃ u, z.matrix *ᵥ u ≤ z.rhs) ↔ ∃ p, z.Fits p := by
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨p,hp,_⟩ := (z.projection u).mp h
    exact ⟨p,hp⟩
  · rintro ⟨p,hp⟩
    exact ⟨vector p,(z.matrix_iff _).mpr hp.rows⟩

end Input
end ATSP.Runtime.OfferLP
