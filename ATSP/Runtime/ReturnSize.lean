/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Dimensions
public import ATSP.Path.ReturnGraph
import Mathlib.Data.Fintype.Card

/-! # Number of vertices and arcs after adjoining returns

The incidence map into physical arcs is injective. This bounds the
product coupling even if every pair of positive ports is retained.
All estimates count the entire index types before removing zero arcs.
-/

set_option synthInstance.maxSize 4096
@[expose] public section
namespace ATSP.Runtime.Dimensions
open ATSP.Path ATSP.Path.Rooted Fintype

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {hx : PathFeasible s t x} {R : Finset V}

def incidences (n : ℕ) := (n+1)*(n+1)
def tickets (n : ℕ) :=
  incidences n + (incidences n + (incidences n + (n + incidences n * incidences n)))
def pathVertices (n : ℕ) := hubs n + n * 2
def pathArcs (n : ℕ) := joints n + tickets n

theorem crossing (hx : PathFeasible s t x) (hr : Representatives x R) :
    card (Option (Crossing hx R)) ≤ incidences (card V) := by
  have h := card_le_of_injective _ (dep_injective hx hr)
  rw [card_prod,card_option (α := V)] at h
  exact h

theorem coupling (C : Chain hx R) :
    card (Rooted.Coupling C) ≤ card (Crossing hx R) * card (Crossing hx R) := by
  let f (a : Rooted.Coupling C) : Crossing hx R × Crossing hx R :=
    (a.1,⟨C.next a.1.1,a.2⟩)
  have hi : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ h
    obtain ⟨rfl,hb⟩ := Prod.mk.inj h
    obtain rfl : b = b' := eq_of_heq (Sigma.mk.inj_iff.mp hb).2
    rfl
  rw [← card_prod]
  exact card_le_of_injective _ hi

theorem ticket_bound (C : Chain hx R) (hr : Representatives x R) :
    card (Ticket C) ≤ tickets (card V) := by
  have h := crossing hx hr
  have h' : card (Crossing hx R) ≤ incidences (card V) := by
    rw [card_option] at h
    exact (Nat.le_succ _).trans h
  have hc := (coupling C).trans (Nat.mul_le_mul h' h')
  have hr' : card R ≤ card V := card_le_of_injective _ Subtype.val_injective
  simp only [Ticket,card_sum]
  exact Nat.add_le_add h (Nat.add_le_add h' (Nat.add_le_add h' (Nat.add_le_add hr' hc)))

theorem spliced (C : Chain hx R) (hr : Representatives x R)
    {Y : Prices.Shore {s,t} → ℚ} {P : ReturnPlan hx R} {σ τ : ℚ} (B : Adjusted P Y σ τ) :
    card (Hub V B.U B.G ⊕ R × Bool) ≤ pathVertices (card V) ∧
    card (Joint B.E B.G ⊕ Ticket C) ≤ pathArcs (card V) := by
  have hr' : card R ≤ card V := card_le_of_injective _ Subtype.val_injective
  obtain ⟨hv,he⟩ := path B
  rw [card_sum,card_prod (α := R) (β := Bool),card_bool,card_sum (α := Joint B.E B.G)]
  exact ⟨Nat.add_le_add hv (Nat.mul_le_mul_right _ hr'),Nat.add_le_add he (ticket_bound C hr)⟩

end ATSP.Runtime.Dimensions
