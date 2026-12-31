/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRegionAssembly
public import ATSP.Runtime.ReturnTimeRegionRecords

/-! # From a paid package to a returned open walk in binary polynomial time -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Prices.Compact


variable {Ω : Type} {R : Type} [Code R]
    {e : Ω → R} {n : Ω → ℕ} {s t : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))}
    {p : ∀ u, Point (Fin (n u))} {D : ∀ u, Finset (Fin (n u))}
    {c : ∀ u, DirectedMetric (Fin (n u))}
    {feas : ∀ u, PathFeasible (s u) (t u) (x u)} {P : ∀ u, ReturnPlan (feas u) (D u)}
    {σ τ : Ω → ℚ}
    {B : ∀ u, Adjusted (P u) (Compact.prices (p u) {s u,t u}) (σ u) (τ u)}
theorem regional_time (z : Core e x p s t) (hd : HasVertices e D) (hp : Ready e P)
    (rep : ∀ u, Representatives (x u) (D u))
    (H : ∀ u, System (terminals (s u) (t u)) (arcCost (c u)) (x u)
      (Compact.prices (p u) {s u,t u}) (p u).π)
    (bound : ∀ u a, x u a ≤ (Capacity.cap (Fintype.card (Fin (n u))) : ℚ))
    (hl : ∀ u, 2 ≤ σ u) (hu : ∀ u, σ u ≤ 3) (hs : Runs e σ)
    (ord : ∀ u, Return.OrderedData (finOrder (n u)).full (B u))
    (ho : Runs e (fun u => (B u).o))
    (hg : OptionTape.HasRecords e (fun u => (B u).F))
    (ha : Scan e (fun u => List.finRange (B u).n)
      (fun u i => (OptionTape.vector ((B u).D.φ i),OptionGate.rates ((B u).a i),OptionGate.plan ((B u).D.p i)))) :
    Reach.HasOrder e (fun u => Return.compute (finOrder (n u)).full (orderOf rep feas u)
      (routing H u) (metricOf x (fun u => (H u).nonneg) u) (rep u) (hl u) (ord u)) := by
  let q : Ω → Packet Unit := fun u => ⟨n u,s u,t u,x u,p u,D u,c u,feas u,rep u,H u,P u,
    σ u,hl u,hu u,fun _ => ()⟩
  let r : Ω → Region.Task := fun u => ⟨q u,τ u,B u,ord u⟩
  have h : Region.Readable e r := ⟨z,hd,hs,ho,hg,ha⟩
  exact Region.assembled h hp bound fun _ hf => Region.records_time h hf

end ATSP.Runtime.ReturnTime
