/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeWiringMachine

/-! # From a return plan and its regional solver to the entire returned path -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Prices.Compact


variable {Ω : Type} {R A B : Type} [Code R] [Code A] [Code B] [DecidableEq A] [DecidableEq B]
    {e : Ω → R} {n : Ω → ℕ} {s t : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))}
    {p : ∀ u, Point (Fin (n u))} {D : ∀ u, Finset (Fin (n u))}
    {c : ∀ u, DirectedMetric (Fin (n u))}
    {feas : ∀ u, PathFeasible (s u) (t u) (x u)} {P : ∀ u, ReturnPlan (feas u) (D u)}
    {U E : Ω → Type} [∀ u, DecidableEq (U u)] [∀ u, DecidableEq (E u)]
    [∀ u, Fintype (U u)] [∀ u, Fintype (E u)]
    {vs : ∀ u, List (U u)} {es : ∀ u, List (E u)}
    {σ : Ω → ℚ} {G : ∀ u, RegionGraph (U u) (E u) (feas u) (σ u)}
    {a : ∀ u, U u ↪ A} {b : ∀ u, E u ↪ B}
    {regional : ∀ u, (E u → ℚ) → E u → Return.Record (Fin (n u))}
theorem wiring_time (z : Core e x p s t) (hd : HasVertices e D) (hp : Ready e P)
    (rep : ∀ u, Representatives (x u) (D u))
    (H : ∀ u, System (terminals (s u) (t u)) (arcCost (c u)) (x u)
      (prices (p u) {s u,t u}) (p u).π)
    (hl : ∀ u, 2 ≤ σ u) (hu : ∀ u, σ u ≤ 3) (hs : Runs e σ)
    (nodes : ∀ u i, i ∈ vs u) (arcs : ∀ u i, i ∈ es u)
    (hv : Scan e vs (fun u => a u))
    (he : Scan e es (fun u i => (b u i,a u ((G u).edge i).1,a u ((G u).edge i).2,
      (G u).fixed i,(G u).mass i,(G u).cost i)))
    (hb : ∀ u i, (G u).mass i ≤ (EulerStack.limit (n u) : ℚ))
    (ha : Query e (I := fun u => Station (Fin (n u))) (fun _ => stationCode)
      (fun u i => a u ((G u).station i)))
    (hr : ∀ f : ∀ u, E u → ℚ, Query e (fun u => b u) f →
      Scan e es (fun u i => partCode (regional u (f u) i))) :
    Reach.HasOrder e (fun u => Return.output (orderOf rep feas u) (P u) (routing H u)
      (metricOf x (fun u => (H u).nonneg) u) (G u) (rep u) (hl u)
      (finOrder (n u)).full (nodes u) (arcs u) (regional u)) := by
  let q : Ω → Packet A := fun u => ⟨n u,s u,t u,x u,p u,D u,c u,feas u,rep u,H u,P u,
    σ u,hl u,hu u,fun i => a u ((G u).station i)⟩
  let w : Ω → Wiring.Scene A B := fun u =>
    { q := q u
      U := U u
      E := E u
      G := G u
      a := a u
      b := b u
      station := fun _ => rfl
      vs := vs u
      es := es u
      nodes := nodes u
      arcs := arcs u
      bound := hb u
      regional := regional u }
  have h : Wiring.Visible e w := ⟨⟨z,hd,hp,hs,ha⟩,hv,he⟩
  exact h.output (hr _ h.regional_flow)

end ATSP.Runtime.ReturnTime
