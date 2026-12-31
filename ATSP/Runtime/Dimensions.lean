/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Adjusted
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.GCongr

/-! # Dimensions of the staged networks, including inactive gate labels

Count the entire dense index types. Sparsification is unnecessary for
polynomial size. The path case includes the subdivision vertex, two
stations per arc and both wires of every possibly clipped link.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Dimensions
open Network.Stages Deletion Scaled ATSP.Path ATSP.Path.Rooted
open Fintype

def ports (v : ℕ) := 2 * (2 * (v * v))
def kinds (v : ℕ) := 3 + ports v * ports v
def gates (v : ℕ) := v * kinds v
def boundaries (v : ℕ) := (v*v + v * (2 * (v*v)) * (2 * (2 * kinds v + 1))) + 1
def packets (v : ℕ) := v * v * boundaries v
def wires (v : ℕ) := packets v * (v+v+1)
def vertices (v : ℕ) := v + packets v * (v+v) + gates v * 2
def arcs (v : ℕ) := wires v + gates v
def hubs (v : ℕ) := vertices (v+1) + (v+1) * (v+1) * 2
def joints (v : ℕ) := wires (v+1) + (wires (v+1) + gates (v+1))

universe u
variable {V : Type u} [Fintype V] {n : ℕ} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ}

theorem kinds_eq (V : Type u) [Fintype V] : card (Local.G V) = kinds (card V) := by
  simp [Local.G,Local.Port,kinds,ports,card_sum,card_prod]

theorem keys (h : n ≤ card V) : card (Key V n) ≤ gates (card V) := by
  simp only [Key,card_prod,card_fin,kinds_eq]
  exact Nat.mul_le_mul_right _ h

variable [DecidableEq V] (D : Ledger x T σ τ)

theorem labels (h : n ≤ card V) : card D.Label ≤ packets (card V) := by
  have hh := D.size
  rw [kinds_eq] at hh
  simp only [Ledger.Label,Network.Portions.Packet,card_prod,card_prod,Fintype.card_coe]
  apply Nat.mul_le_mul_left
  refine hh.trans ?_
  unfold boundaries
  gcongr

theorem links (h : n ≤ card V) : card D.E ≤ wires (card V) := by
  unfold Ledger.E Link
  rw [card_prod,card_fin]
  exact Nat.mul_le_mul (labels D h) (Nat.add_le_add_right (Nat.add_le_add h h) 1)

theorem sites (h : n ≤ card V) :
    card (Place V D.Label (n+n) ⊕ Key V n × Bool) ≤ vertices (card V) := by
  unfold Network.Stages.Place
  rw [card_sum,card_sum,card_prod,card_fin,card_prod (α := Key V n),card_bool]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul (labels D h)
    (Nat.add_le_add h h)) _) (Nat.mul_le_mul_right 2 (keys h))

theorem tour {B S : Finset V} {Y : Prices.Shore B → ℚ} {f : Fin n → Node x Y}
    (F : Control f S) (L : Ledger x (fun i => (f i).zone) σ τ) :
    card (Place V L.Label (n+n) ⊕ Key V n × Bool) ≤ vertices (card V) ∧
    card (L.E ⊕ Key V n) ≤ arcs (card V) := by
  have h := (Nat.le_add_right n S.card).trans F.schedule.size
  rw [card_sum (α := L.E)]
  exact ⟨sites L h,Nat.add_le_add (links L h) (keys h)⟩

theorem path {s t : V} {hx : PathFeasible s t x} {R : Finset V}
    {Y : Prices.Shore {s,t} → ℚ} {P : ReturnPlan hx R} (B : Adjusted P Y σ τ) :
    card (Hub V B.U B.G) ≤ hubs (card V) ∧
    card (Joint B.E B.G) ≤ joints (card V) := by
  have h := (Nat.le_add_right B.n _).trans B.F.schedule.size
  have hl := links B.D h
  have hs := sites B.D h
  have hg := keys h
  rw [card_option] at hl hs hg
  unfold Hub Station Joint Arc
  rw [card_sum,card_prod (β := Bool) (α := Option V × Option V),card_bool,
      card_prod (α := Option V) (β := Option V),card_option,
      card_sum (α := B.E),card_sum (α := B.E)]
  exact ⟨Nat.add_le_add_right hs _,Nat.add_le_add hl (Nat.add_le_add hl hg)⟩

end ATSP.Runtime.Dimensions
