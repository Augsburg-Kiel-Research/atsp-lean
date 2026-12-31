/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.ScaleTwo
public import ATSP.Scale.Search
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The finite-size tour reduction with a common scale

The endpoint search uses the rational objective before rounding. The
auxiliary real distribution is eliminated in the proof. Only the chosen
plan has to be realized. -/

@[expose] public section
noncomputable section
namespace ATSP.Deletion
open Finset Scale Certificate.Tour.Scales Network ATSP.Path

variable {V : Type*} [DecidableEq V] [Fintype V] {B S : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y}

/-- The seed cost is separate. All tested networks use the *same*
schedule, both for the endpoint tests and the mean estimate. -/
structure Family (c : DirectedMetric V) {n : ℕ} (f : Fin n → Node x Y)
    (P W : ℚ) where
  T : Finset ℚ
  cost : Score
  lines : Lines
  build : ∀ q ∈ tests T, ∀ o, ∃ p : Plan V c, p.price ≤ W + cost q o
  envelope : ∀ q ∈ tests T, ∀ o, (cost q o : ℝ) ≤ trial lines T q o
  localBounds : ∀ D : Distribution (cuts T) rows, ∃ gate : Fin n → Charge,
    (∀ i, expectation D.law (gate i) ≤ (allowance + 4*eps) * (f i).A) ∧
    ∀ s, 2 ≤ s → s < 3 → ∀ o, value lines T s o ≤ s*P + ∑ i, gate i s o

theorem Family.select {P W : ℚ} (F : Family c f P W) (h : Schedule x Y S f)
    (hp : 0 ≤ P) (he : ∑ R, Y R = P) :
    ∃ p : Plan V c, p.price ≤ W + 207907096 / 100000000 * P +
      (3585/1000 + 4/100000000) * (P - paid Y S) := by
  obtain ⟨D⟩ := certified (cuts F.T)
  obtain ⟨gate,hb,hu⟩ := F.localBounds D
  have cov : ∑ i, ((f i).A : ℝ) ≤ ((P - paid Y S : ℚ) : ℝ) := by
    exact_mod_cast (h.identity.trans (by rw [he])).le
  obtain ⟨q,hq,o,ht⟩ := D.choose univ gate (fun i => (f i).A) P (P - paid Y S : ℚ)
    F.lines (by exact_mod_cast hp) cov (fun i _ => hb i) hu
  obtain ⟨hm,hc⟩ := search_spec F.T F.cost
  have best := (Rat.cast_le.mpr (hc q hq o)).trans ((F.envelope q hq o).trans ht)
  obtain ⟨p,hp⟩ := F.build _ hm (search F.T F.cost).2
  refine ⟨p,hp.trans ?_⟩
  apply Rat.cast_le (K := ℝ) |>.mp
  push_cast at best ⊢
  linarith only [best]

/-- Obligations still to be supplied by the graph argument and local tables. -/
def Assembly (c : DirectedMetric V) (r : V) : Prop :=
  ∀ (x : Amount V) (Y : Prices.Shore {r} → ℚ) (π : V → ℚ) (s : V) (l : List V),
    TourFeasible x → (∀ u, TourFeasible u → price c.cost x ≤ price c.cost u) →
    Prices.System 0 (Prices.arcCost c) x Y π → ∑ R, Y R = price c.cost x →
    SupportWalk x s s l → l.length ≤ 3 * Fintype.card V →
    ∃ (n : ℕ) (f : Fin n → Node x Y), Schedule x Y (s :: l).toFinset f ∧
      Nonempty (Family c f (price c.cost x) (charge c.cost s l))

theorem Assembly.seed {r : V} (h : Assembly c r) : Cover.Interval.SeedEstimate c r := by
  intro x Y π s l hx opt sys he hl len
  obtain ⟨n,f,hf,⟨F⟩⟩ := h x Y π s l hx opt sys he hl len
  obtain ⟨p,hp⟩ := F.select hf (Cover.nonnegative _ hx.nonneg) he
  obtain ⟨xs,ham,cost⟩ := p.tour r
  exact ⟨xs,ham,cost.trans hp⟩

theorem finite_tour (c : DirectedMetric V) (r : V) (hn : 2 ≤ Fintype.card V)
    (h : 64 ≤ Fintype.card V → Assembly c r) :
    ∃ xs, Cover.Guarantee c r xs (Cover.coefficient (Fintype.card V)) :=
  Cover.Interval.of_seed_estimate c r hn fun hn' => (h hn').seed

end ATSP.Deletion
