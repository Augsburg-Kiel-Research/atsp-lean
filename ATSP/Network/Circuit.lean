/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Realization
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin

/-! # Labelled networks without a numbering convention

An arc can have a structured name, for example a stage on an original
arc or a central gate. Characterize conservation by telescoping against
arbitrary potentials. Numbering the arcs and vertices preserves both the
objective and the multiset of realized arcs. -/

@[expose] public section
noncomputable section
namespace ATSP.Network
open Finset Matrix Cslib.Matrix.TotalUnimodularity

variable {V U E : Type*} [Fintype E] {n m : ℕ}

def net (a : E → U × U) (x : E → ℚ) (π : U → ℚ) :=
  ∑ e, x e * (π (a e).1 - π (a e).2)

def Circulation (a : E → U × U) (x : E → ℚ) : Prop := ∀ π, net a x π = 0

def number (a : E → U × U) (i : E ≃ Fin n) (j : U ≃ Fin m) (k : Fin n) : Fin m × Fin m :=
  (j (a (i.symm k)).1,j (a (i.symm k)).2)

theorem net_number (a : E → U × U) (x : E → ℚ) (i : E ≃ Fin n) (j : U ≃ Fin m)
    (π : Fin m → ℚ) :
    net (number a i j) (x ∘ i.symm) π = net a x (π ∘ j) := by
  exact Fintype.sum_equiv i.symm _ _ fun _ => rfl

variable {a : E → U × U} {lo hi : E → ℤ} {x : E → ℚ}

theorem Circulation.feasible (h : Circulation a x)
    (box : ∀ e, (lo e : ℚ) ≤ x e ∧ x e ≤ (hi e : ℚ))
    (i : E ≃ Fin n) (j : U ≃ Fin m) :
    Feasible (number a i j) (lo ∘ i.symm) (hi ∘ i.symm) (x ∘ i.symm) := by
  let b := number a i j
  refine ⟨fun k => box _, fun r => ?_⟩
  let π := fun v : Fin m => if r = v then (1:ℚ) else 0
  have he (k : Fin n) : (digraphIncMatrix b r k : ℚ) = π (b k).1 - π (b k).2 := by
    by_cases h : (b k).1 = (b k).2
    · simp [digraphIncMatrix,h]
    by_cases h' : r = (b k).1
    · simp [π,digraphIncMatrix,h,h']
    · simp [π,digraphIncMatrix,h,h']; split <;> simp
  have hz : ((digraphIncMatrix b).map (Int.cast : ℤ → ℚ) *ᵥ (x ∘ i.symm)) r = 0 := by
    rw [← h (π ∘ j),← net_number a x i j π]
    exact sum_congr (show (univ : Finset (Fin n)) = univ from rfl) fun k _ => (congrArg (· * x (i.symm k)) (he k)).trans (mul_comm _ _)
  simp only [b] at hz
  simp [hz]

theorem Feasible.pull {z : Fin n → ℚ} (i : E ≃ Fin n) (j : U ≃ Fin m)
    (h : Feasible (number a i j) (lo ∘ i.symm) (hi ∘ i.symm) z) :
    Circulation a (z ∘ i) ∧ ∀ e, (lo e : ℚ) ≤ z (i e) ∧ z (i e) ≤ (hi e : ℚ) := by
  refine ⟨fun π => ?_,fun e => ?_⟩
  · have eq := net_number a (z ∘ i) i j (π ∘ j.symm)
    have h₁ : (z ∘ i) ∘ i.symm = z := by ext; simp
    have h₂ : (π ∘ j.symm) ∘ j = π := by ext; simp
    rw [h₁,h₂] at eq
    exact eq.symm.trans (h.tele _)
  · simpa using h.1 (i e)

structure Circuit (U E : Type*) [Fintype E] where
  edge : E → U × U
  low : E → ℤ
  high : E → ℤ
  toll : E → ℚ
  mass : E → ℚ
  range : ∀ e, (low e : ℚ) ≤ mass e ∧ mass e ≤ (high e : ℚ)
  low_nn : ∀ e, 0 ≤ low e
  balanced : Circulation edge mass

namespace Circuit
variable {C : Circuit U E} {z : E → ℚ}

structure Rounding (C : Circuit U E) (z : E → ℚ) : Prop where
  conserved : Circulation C.edge z
  range : ∀ e, (C.low e : ℚ) ≤ z e ∧ z e ≤ (C.high e : ℚ)
  integral : ∀ e, ∃ k : ℕ, z e = k

def bill (C : Circuit U E) (z : E → ℚ) := ∑ e, C.toll e * z e

variable [DecidableEq V] [Fintype V] {c : DirectedMetric V}

def result (C : Circuit U E) (z : E → ℚ) (s : U → V) (w : E → List V) : Amount V :=
  fun p => ∑ e, z e * visits (s (C.edge e).1) (w e) p

def Decodes (C : Circuit U E) (c : DirectedMetric V) (fixed : ℚ) : Prop :=
  ∀ z, C.Rounding z → ∃ (s : U → V) (w : E → List V) (Z : Finset V),
    (∀ e, z e ≠ 0 → finish (s (C.edge e).1) (w e) = s (C.edge e).2) ∧
    (∑ e, charge c.cost (s (C.edge e).1) (w e) * z e) ≤ fixed + C.bill z ∧
    Attachment.Layered (C.result z s w) Z

theorem plan [Fintype U] {fixed : ℚ} (h : C.Decodes c fixed) :
    ∃ p : Plan V c, p.price = fixed + C.bill C.mass := by
  let i := Fintype.equivFin E
  let j := Fintype.equivFin U
  have decode : ∀ z, Feasible (number C.edge i j) (C.low ∘ i.symm) (C.high ∘ i.symm) z →
      (∀ k, ∃ a : ℕ, z k = a) →
      ∃ s w Z, Expansion c (number C.edge i j) z (fixed + (C.toll ∘ i.symm) ⬝ᵥ z) s w Z := by
    intro z hz hn
    obtain ⟨hc,hr⟩ := hz.pull i j
    obtain ⟨s,w,Z,he,hw,hl⟩ := h (z ∘ i) ⟨hc,hr,fun e => hn _⟩
    refine ⟨s ∘ j.symm,w ∘ i.symm,Z,?_,?_,?_⟩
    · intro k hk
      simpa [number] using he (i.symm k) (by simp [hk])
    · have eq : C.bill (z ∘ i) = (C.toll ∘ i.symm) ⬝ᵥ z :=
        Fintype.sum_equiv i _ _ fun e => by simp
      rw [← eq]
      exact le_trans (le_of_eq (Fintype.sum_equiv i.symm _ _ fun k => by simp [number])) hw
    · have eq : realize (number C.edge i j) z (s ∘ j.symm) (w ∘ i.symm) =
          C.result (z ∘ i) s w := by
        funext e
        exact Fintype.sum_equiv i.symm _ _ fun k => by simp [number]
      rw [eq]
      exact hl
  refine ⟨⟨_,_,_,_,_,fun k => C.low_nn _,_,_,fixed,
    C.balanced.feasible C.range i j,decode⟩,?_⟩
  exact congrArg (fixed + ·) (Fintype.sum_equiv i.symm _ _ fun k => rfl)

end Circuit
end ATSP.Network
