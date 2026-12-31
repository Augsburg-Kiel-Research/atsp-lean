/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoundEquality
public import ATSP.Runtime.Compact
public import ATSP.Runtime.PriceSolve
public import ATSP.Runtime.TariffLPBits

/-! # Small optimal points for the compact cut and pricing programs -/

set_option synthInstance.maxSize 1024

@[expose] public section
namespace ATSP.Runtime.Bound
open Finset Matrix Compact
open ATSP.Prices.Compact (after_initial)
open ATSP.Prices.Compact.TariffLP (Maximum)

variable {V : Type*} [Fintype V] [DecidableEq V] {k m : ℕ} {p : Input V}
    {B : Finset V} {b : V → ℚ} {c : DirectedMetric V}

def primalLength (n k : ℕ) :=
  eqLength (n^3 + 3*n^2 + n) (2*n^3 + 3*n^2) k

/-- Only the bounds on the right hand side enter the size estimate. -/
theorem compact (hb : ∀ i, Bits (p.rhs i) k) (h : ∃ z, p.Feasible z) (c : DirectedMetric V) :
    ∃ z, Optimal p c z ∧ Common z (primalLength (Fintype.card V) k) := by
  have ha (i j) := (matrix_bits p i j).mono (Nat.zero_le k)
  have bd (x : Col V → ℚ) (hx : 0 ≤ x) : 0 ≤ objective c ⬝ᵥ x := by
    rw [evaluate]
    exact sum_nonneg fun i _ =>
      sum_nonneg fun j _ => mul_nonneg (c.nonneg i j) (hx (arc (i,j)))
  obtain ⟨z,hn,he,ho,hc⟩ := minimum ha hb h ⟨0,fun x hx _ => bd x hx⟩
  rw [(size V).1,(size V).2] at hc
  exact ⟨z,⟨⟨hn,he⟩,fun x hx => ho x hx.1 hx.2⟩,hc⟩

theorem tour (r : V) (c : DirectedMetric V) :
    ∃ z, Optimal (Compact.tour r) c z ∧ Common z (primalLength (Fintype.card V) 0) := by
  obtain ⟨x,hx⟩ := (tour_solver r c).1
  exact compact (tour_bits r) ⟨x,hx.1⟩ c

theorem path {s t : V} (hst : s ≠ t) (c : DirectedMetric V) :
    ∃ z, Optimal (Compact.path s t) c z ∧ Common z (primalLength (Fintype.card V) 0) := by
  obtain ⟨x,hx⟩ := (path_solver hst c).1
  exact compact (path_bits s t) ⟨x,hx.1⟩ c

theorem subtree {x φ : Amount V} {T : Finset V} (hx : ∀ e, Bits (x e) k) (hφ : ∀ e, Bits (φ e) k)
    (h : ∃ z, (Compact.subtree T x φ (1-outgoing φ T)).Feasible z) :
    ∃ z, (Compact.subtree T x φ (1-outgoing φ T)).Feasible z ∧
      Common z (primalLength (Fintype.card V) (Compact.rhsLength (Fintype.card V) k)) := by
  let c : DirectedMetric V := ⟨fun _ _ => 0,fun _ _ => le_rfl,fun _ => rfl,fun _ _ _ => by simp⟩
  obtain ⟨z,hz,hc⟩ := compact (subtree_bits T x φ hx hφ) h c
  exact ⟨z,hz.1,hc⟩

def pricingLength (n k m : ℕ) :=
  optLength (2*n^3 + 4*n^2 + 1) (n^3 + n^2 + n) (Prices.Compact.TariffLP.rhsLength n k m)

theorem pricing {x a : Amount V} (hb : ∀ i, Bits (b i) 0)
    (ha : ∀ e, Bits (a e) k) (hx : ∀ e, Bits (x e) m) (h : ∃ w, Maximum B b a x w) :
    ∃ w, Maximum B b a x w ∧ Common w (pricingLength (Fintype.card V) k m) := by
  obtain ⟨w,hw⟩ := h
  have mat (i j) := (Prices.Compact.TariffLP.matrix_bits B hb x i j).mono
    (Nat.zero_le (Prices.Compact.TariffLP.rhsLength (Fintype.card V) k m))
  obtain ⟨z,hz,ho,hc⟩ := maximum (c := Prices.Compact.TariffLP.objective V)
    mat (Prices.Compact.TariffLP.rhs_bits ha hx) ⟨w,hw.1⟩
    ⟨_,Set.forall_mem_image.mpr hw.2⟩
  rw [(Prices.Compact.TariffLP.size V).1,(Prices.Compact.TariffLP.size V).2] at hc
  exact ⟨z,⟨hz,ho⟩,hc⟩

theorem initial (hb : ∀ i, Bits (b i) 0) (hc : ∀ i j, Bits (c.cost i j) k)
    (h : ∃ z, (Compact.initial B b).Feasible z) :
    let n := Fintype.card V
    ∃ z, Optimal (Compact.initial B b) c z ∧ Common z (primalLength n 0) ∧
      ∃ w, Maximum B b (Prices.arcCost c) (project z) w ∧
        Common w (pricingLength n k (primalLength n 0)) := by
  obtain ⟨z,hz,hn⟩ := compact (initial_bits B b hb) h c
  exact ⟨z,hz,hn,pricing hb (fun _ => hc _ _) (fun _ => hn.bits _) (after_initial hz).1⟩

end ATSP.Runtime.Bound
