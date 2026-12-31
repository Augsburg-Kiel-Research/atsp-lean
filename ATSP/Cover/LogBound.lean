/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Cover.Representatives
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith

/-!
# The floor-logarithmic bound of Appendix E

At each stage connect the active vertices using a loopless minimum-cost
permutation, keep local minima, and recurse. The union has at most 2n arc
copies. A single tour is simultaneously competitive against all common
upper bounds for the costs of cheapest covers.
-/

@[expose] public section
namespace ATSP.Cover

open Finset Network Cslib.Algorithms.Lean.TSP
variable {V : Type*}

/-- A procedure assigning a loopless cover to each active set. -/
structure Selector (V : Type*) where
  get : (U : Finset V) → 2 ≤ U.card → Equiv.Perm U
  free : ∀ U h i, get U h i ≠ i

def Cheapest (c : DirectedMetric V) (pick : Selector V) : Prop :=
  ∀ (U : Finset V) h (σ : Equiv.Perm U), (∀ i, σ i ≠ i) → cost c (pick.get U h) ≤ cost c σ

/-- Finite minimization suffices for existence. Execution uses a matching
subroutine satisfying `Cheapest` and does not enumerate the permutations. -/
theorem CoverBound.exists_cheapest {c : DirectedMetric V} {P : ℚ} (h : CoverBound c P) :
    ∃ pick : Selector V, Cheapest c pick := by
  classical
  have best (U : Finset V) (hu : 2 ≤ U.card) :
      ∃ π : Equiv.Perm U, (∀ i, π i ≠ i) ∧
        ∀ σ : Equiv.Perm U, (∀ i, σ i ≠ i) → cost c π ≤ cost c σ := by
    let A := univ.filter (fun σ : Equiv.Perm U => ∀ i, σ i ≠ i)
    obtain ⟨σ, hd, _⟩ := h U hu
    obtain ⟨π, hπ, hm⟩ := exists_min_image A (cost c)
      ⟨σ, mem_filter.mpr ⟨mem_univ _, hd⟩⟩
    exact ⟨π, (mem_filter.mp hπ).2, fun τ ht => hm τ (mem_filter.mpr ⟨mem_univ _, ht⟩)⟩
  choose get hget using best
  exact ⟨⟨get, fun U hu => (hget U hu).1⟩, fun U hu => (hget U hu).2⟩

theorem Cheapest.le {c : DirectedMetric V} {P : ℚ} {pick : Selector V}
    (h : Cheapest c pick) (hp : CoverBound c P) (U : Finset V) (hu : 2 ≤ U.card) :
    cost c (pick.get U hu) ≤ P := by
  obtain ⟨σ, hd, hs⟩ := hp U hu
  exact (h U hu σ hd).trans hs

variable [DecidableEq V]

/-- Union, with multiplicity, of the permutation arcs in all rounds. -/
def gather (rank : V → ℕ) (pick : Selector V) : ℕ → Finset V → Amount V
  | 0, _ => 0
  | n + 1, U =>
    if h : 2 ≤ U.card then
      let σ := pick.get U h
      arcs σ + gather rank pick n (representatives rank σ)
    else 0

private theorem trivial_linked (U : Finset V) (h : ¬2 ≤ U.card) : Linked U 0 := by
  intro S _
  by_cases hs : ∃ v ∈ U, v ∈ S
  · obtain ⟨v,hv,hs⟩ := hs
    left
    intro w hw
    have he := card_le_one.mp (show U.card ≤ 1 by omega) w hw v hv
    exact he.symm ▸ hs
  · exact .inr fun v hv hvs => hs ⟨v,hv,hvs⟩

variable [Fintype V]

omit [DecidableEq V] in
private theorem price_add (c : V → V → ℚ) (x y : Amount V) :
    price c (x + y) = price c x + price c y := by
  simp [price, mul_add, sum_add_distrib]

structure Combined (c : DirectedMetric V) (P : ℚ) (n : ℕ) (U : Finset V)
    (x : Amount V) : Prop where
  integer : Multiplicities x
  balanced : ∀ v, div x v = 0
  linked : Linked U x
  size : mass x ≤ 2 * U.card
  bound : price c.cost x ≤ n * P

private theorem empty_combined (c : DirectedMetric V) {P : ℚ} (hp : 0 ≤ P) (n : ℕ)
    (U : Finset V) (hu : ¬2 ≤ U.card) : Combined c P n U 0 := by
  refine ⟨fun _ => ⟨0, by simp⟩, fun v => by simp [div], trivial_linked U hu, ?_, ?_⟩
  · simp [mass, price]
  · simpa [price] using mul_nonneg (Nat.cast_nonneg n) hp

theorem gather_spec {rank : V → ℕ} (hr : Function.Injective rank)
    {pick : Selector V} {c : DirectedMetric V} {P : ℚ}
    (hc : Cheapest c pick) (hp : CoverBound c P) (hn : 0 ≤ P)
    (n : ℕ) (U : Finset V) (hs : Nat.log 2 U.card ≤ n) :
    Combined c P n U (gather rank pick n U) := by
  induction n generalizing U with
  | zero =>
    exact empty_combined c hn _ U (fun h => (Nat.log_pos (by decide : 1 < 2) h).not_ge hs)
  | succ n ih =>
    rw [gather]
    by_cases h : 2 ≤ U.card
    · rw [dite_eq_left h]
      let σ := pick.get U h
      let R := representatives rank σ
      have half : R.card ≤ U.card / 2 := representatives_half _ _
      rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) h] at hs
      have hs' : Nat.log 2 R.card ≤ n :=
        (Nat.log_mono_right half).trans (Nat.le_of_succ_le_succ hs)
      let y := gather rank pick n R
      have hy : Combined c P n R y := ih R hs'
      change Combined c P (n+1) U (arcs σ + y)
      refine ⟨?_, ?_, linked_add hr (pick.free U h) hy.integer hy.linked, ?_, ?_⟩
      · intro e
        obtain ⟨a, ha⟩ := arcs_integral σ e
        obtain ⟨b, hb⟩ := hy.integer e
        exact ⟨a + b, by simp [ha, hb]⟩
      · intro v
        simp only [div, Pi.add_apply, sum_add_distrib]
        have he := balance_arcs σ v
        have hf := hy.balanced v
        unfold div at he hf
        linarith
      · change price _ (_ + _) ≤ _
        rw [price_add]
        change mass (arcs σ) + mass y ≤ _
        rw [mass_arcs]
        have bound : 2 * (R.card : ℚ) ≤ U.card :=
          by exact_mod_cast (show 2 * R.card ≤ U.card by omega)
        linarith only [hy.size, bound]
      · rw [price_add, price_arcs, Nat.cast_succ]
        have hle : cost c σ ≤ P := hc.le hp U h
        linarith only [hle, hy.bound]
    · rw [dite_eq_right h]
      exact empty_combined c hn _ U h

/-- The selected Euler walk uses at most twice as many arcs as vertices. -/
theorem Combined.euler {c : DirectedMetric V} {P : ℚ} {n : ℕ} {x : Amount V}
    (h : Combined c P n univ x) {vertices : List V} (hv : ∀ v, v ∈ vertices) (r : V) :
    EulerWalk r r x (Network.euler vertices r x) ∧
    (Network.euler vertices r x).length ≤ 2 * Fintype.card V := by
  have hb : Boundary r r x := fun v => by rw [h.balanced, sub_self]
  have he := euler_spec hv h.integer hb fun S hs hr _ =>
    h.linked.incoming_pos h.integer h.balanced S hs (fun eq => hr (eq.symm ▸ mem_univ r))
  exact ⟨he, by exact_mod_cast he.length_eq.le.trans h.size⟩

/-- Compute the internal list of a tour with any fixed cover oracle and ordering. -/
def tour (rank : V → ℕ) (pick : Selector V) (vertices : List V) (r : V) : List V :=
  shortcut r r (Network.euler vertices r (gather rank pick (Nat.log 2 (Fintype.card V)) univ))

theorem tour_spec {rank : V → ℕ} (hr : Function.Injective rank) {pick : Selector V}
    {vertices : List V} (hv : ∀ v, v ∈ vertices) {c : DirectedMetric V} {P : ℚ}
    (hc : Cheapest c pick) (hp : CoverBound c P) (hn : 0 ≤ P) (r : V) :
    Hamiltonian r r (tour rank pick vertices r) ∧
    walkCost c.cost r (tour rank pick vertices r) r ≤ (Nat.log 2 (Fintype.card V) : ℚ) * P := by
  have h := gather_spec hr hc hp hn (Nat.log 2 (Fintype.card V)) univ le_rfl
  obtain ⟨ham, le⟩ := (h.euler hv r).1.shortcut_spec c
  exact ⟨ham, le.trans h.bound⟩

theorem CoverBound.uniform {c : DirectedMetric V} {P : ℚ} (hp : CoverBound c P)
    (hn : 0 ≤ P) (r : V) :
    ∃ xs, Hamiltonian r r xs ∧ ∀ Q : ℚ, 0 ≤ Q → CoverBound c Q →
      walkCost c.cost r xs r ≤ (Nat.log 2 (Fintype.card V) : ℚ) * Q := by
  obtain ⟨pick, hc⟩ := hp.exists_cheapest
  let rank := fun v : V => ((Fintype.equivFin V v) : ℕ)
  have hr : Function.Injective rank := fun _ _ he =>
    (Fintype.equivFin V).injective (Fin.ext he)
  have hv : ∀ v : V, v ∈ (univ : Finset V).toList := fun _ => mem_toList.mpr (mem_univ _)
  exact ⟨_, (tour_spec hr hv hc hp hn r).1, fun _ hq h => (tour_spec hr hv hc h hq r).2⟩

theorem CoverBound.hamiltonian {c : DirectedMetric V} {P : ℚ} (hp : CoverBound c P)
    (hn : 0 ≤ P) (r : V) :
    ∃ xs, Hamiltonian r r xs ∧
      walkCost c.cost r xs r ≤ (Nat.log 2 (Fintype.card V) : ℚ) * P := by
  obtain ⟨xs, ham, h⟩ := hp.uniform hn r
  exact ⟨xs, ham, h P hn hp⟩

end ATSP.Cover
