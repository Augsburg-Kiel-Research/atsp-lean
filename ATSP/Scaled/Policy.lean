/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Observation
public import ATSP.Local.Reservation

/-! # Which selections actually have to be compatible -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Network.Portions Network.Stages Deletion

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {B S W M : Finset V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n} {σ τ : ℚ}
    {D : Ledger x (fun i => (f i).zone) σ τ}

set_option synthInstance.maxSize 512

abbrev Awake (F : Control f S) (H : Fin n → Prop) (i : Fin n) :=
  ∀ j, F.Above j i → ¬H j

structure Policy (F : Control f S) (D : Ledger x (fun i => (f i).zone) σ τ)
    (H : Fin n → Prop) : Prop where
  split : ∀ i, Awake F H i → D.φ i = F.lower i
  high : ∀ i, Awake F H i → ¬H i → (D.p i).Only false true
  low : ∀ i, Awake F H i → H i → ∃ b : Bool, Local.Reservation (D.p i) b (F.d i) ∧
    ∀ j, F.Above i j → D.φ j = 0 ∧ (D.p j).Only b false ∧
      ∀ a : V × V, (D.p j).selected (b,false,a) ≤
        x (if b then a else a.swap) - (D.p i).selected (b,true,a)


end ATSP.Scaled
