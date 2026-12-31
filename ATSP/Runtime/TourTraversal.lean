/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.SeededWalk
public import ATSP.Runtime.CapSolver
public import ATSP.Local.Selection
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The traversal cost of the selected tour network

The count is for the explicit recursive traversal, including both
recursive calls when an arc is spent. The seed may be supplied separately.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
noncomputable section
namespace ATSP.Runtime
open Scaled Deletion Network Finset Attachment Cslib.Algorithms.Lean.TSP

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {B : Finset V} {Y : Prices.Shore B → ℚ} {σ τ : ℚ}
    {f : Fin n → Node x Y} {D : Ledger x (fun i => (f i).zone) σ τ}
    {a : Fin n → Tariff V} {z : D.E ⊕ Key V n → ℚ}
    {π : V → ℚ} {c : DirectedMetric V}

def tourBudget (v : ℕ) := 3*v + expansionCap v (Capacity.cap v) 3

theorem traversal {vs : List V} (hv : ∀ i, i ∈ vs) (r : V)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    {u : V} {l : List V} (hs : finish u l = u) (len : l.length ≤ 3 * Fintype.card V)
    (F : Control f (u :: l).toFinset)
    (hx : ∀ e, x e ≤ (Capacity.cap (Fintype.card V) : ℚ)) (hσ : σ ≤ 3)
    (ht : ∀ i, (a i).Covers (D.p i) (f i))
    (hl : ∀ M, Observation F D M → Uniform M (u :: l).toFinset → Uniform M univ)
    (hz : (D.program (Path.toll Y) a).Rounding z)
    (hb : (D.program (Path.toll Y) a).bill z ≤
      (D.program (Path.toll Y) a).bill (D.program (Path.toll Y) a).mass) (p : D.Placement z) :
    ∃ w : Rendering p a,
      let q := visits u l + (D.program (Path.toll Y) a).result z (Rendering.site p) w.walks
      let ys := shortcut r r (euler vs r q)
      Hamiltonian r r ys ∧
      walkCost c.cost r ys r ≤ charge c.cost u l +
        (σ * price (Path.toll Y) x + ∑ i, (a i).total (D.p i) σ) ∧
      (euler vs r q).length ≤ tourBudget (Fintype.card V) ∧
      traceCalls vs (fuel q) r q ≤ 2 * tourBudget (Fintype.card V) + 1 := by
  obtain ⟨w,hw⟩ := bounded_expansion F sys.nonneg hx (k := 3) (by simpa using hσ) hz p ht
  obtain ⟨he,hcost⟩ := seeded_walk hv r sys hs hz (w.supported hz) (w.bill hz)
    (fun M hm he => hl M (w.observe F hz he) hm)
  let q := visits u l + (D.program (Path.toll Y) a).result z (Rendering.site p) w.walks
  have hlen : (euler vs r q).length ≤ tourBudget (Fintype.card V) := by
    rw [← Nat.cast_le (α := ℚ),he.length_eq,seeded_mass,tourBudget,Nat.cast_add]
    exact add_le_add (Nat.cast_le.mpr len) hw
  refine ⟨w,(he.shortcut_spec c).1,(he.shortcut_spec c).2.trans
    (hcost.trans (add_le_add le_rfl (hb.trans_eq (D.cost _ _)))),hlen,?_⟩
  rw [traceCalls_eq]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlen) 1

theorem winner_le {S : Finset V} (F : Control f S) (rates : Fin n → Local.Lines) (K : ℚ) :
    (Local.winner (Local.thresholds F) rates K).1.1 ≤ 3 := by
  unfold Local.winner
  exact (Scale.mem_tests (Scale.search_spec _ _).1).2.1

end ATSP.Runtime
