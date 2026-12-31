/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnPieces
public import ATSP.Runtime.ReturnRun

/-! # Closing and solving an adjusted path ledger

All labels and the sparse tolls are generated from the ledger. The
connectivity argument uses only the observations of the realized walks.
-/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset ATSP.Path ATSP.Path.Rooted Prices Network ATSP.Scaled Cslib.Algorithms.Lean.TSP
open ATSP.Prices.Compact (Point)

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {hx : PathFeasible s t x} {R : Finset V} {p : Point V}
    {P : ReturnPlan hx R} {σ τ : ℚ} {vs : List V} {π : V → ℚ} {c : DirectedMetric V}
    {B : Adjusted P (Compact.prices p {s,t}) σ τ}
    (full : ∀ i, i ∈ vs) (hn : ∀ A, 0 ≤ Compact.prices p {s,t} A)

include full hn in
theorem regional (hr : Representatives x R) (h : B.Connected)
    {es : List B.E} (allWires : ∀ i, i ∈ es) (z : B.Z) (hz : (graph B).Free z) :
    Regional (graph B) P (Compact.prices p {s,t}) z (records B vs es z) := by
  rw [graph_eq] at hz ⊢
  let D := placement B z allWires hz
  refine ⟨D.site,D.rate,D.bill,fun _ => rfl,?_,?_⟩
  · rintro (e|e|g) hu
    · exact wirePath_spec D full hn e hu
    · exact postPath_spec D e hu
    · have hp := gatePath_spec D full hn g hu
      exact ⟨hp.1,hp.2.1⟩
  intro S hs hu v
  have hc : D.Color S := by
    constructor
    · intro i hi uncut
      have hh := hs (.inl i) hi _ (Cover.Interval.last_mem (wirePath_spec D full hn i hi).2.1)
      have hg := D.geometry (.inl i)
      obtain ⟨h₁,h₂⟩ := D.wire i hi
      rw [h₁,h₂,ite_eq_right uncut] at hg
      rw [(Prod.mk.inj hg).1,(Prod.mk.inj hg).2] at hh
      have cmp (o : Bool) (a b : V) : ((orient o (a,b)).1 ∈ S ↔ (orient o (a,b)).2 ∈ S) →
          (a ∈ S ↔ b ∈ S) := by cases o; exact id; exact Iff.symm
      exact cmp B.o _ _ hh
    · intro g hg
      obtain ⟨l,hl,hd,hv⟩ := (gatePath_spec D full hn g hg).2.2
      exact ⟨l,hl,hd,fun k hk =>
        (hs _ hg _ (hv _ List.mem_cons_self)).symm.trans (hs _ hg _ (hv k hk))⟩
  have hm := h _ (hc.observation hr) (uniform_seed hr hu)
  exact component_expansion (uniform_component hr hm v)
    ⟨_,List.mem_toFinset.mpr List.mem_cons_self⟩ (visits_inside _)

variable (C : Chain hx R) (T : Path.Table x (Compact.prices p {s,t})) (d : Metrics x)
    (hr : Representatives x R) (hl : 2 ≤ σ) (h : OrderedData full B)

def compute :=
  output C P T d (graph B) hr hl full (hubs_full h) (joints_full h) (records B vs (wires h))

theorem compute_spec (H : System (terminals s t) (arcCost c) x (Compact.prices p {s,t}) π)
    (hd : Internal (Compact.prices p {s,t}) d) (hc : B.Connected) :
    let l := compute full C T d hr hl h
    Hamiltonian s t l ∧ walkCost c.cost s l t ≤
      σ * price (toll (Compact.prices p {s,t})) x + returns C T d P σ + B.total - (π t - π s) := by
  exact output_spec C P T d (graph B) hr hl full (hubs_full h) (joints_full h)
    (records B vs (wires h)) H hd (regional full H.nonneg hr hc (wires_full h)) (by
      rw [graph_eq]; exact B.price_graph.le)

end ATSP.Runtime.Return
