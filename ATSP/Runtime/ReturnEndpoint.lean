/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnPackage
public import ATSP.Runtime.GateFactory

/-! # Constructing the local plans at a winning rational endpoint

Both directions are priced on a common schedule. Only the winning
direction invokes the local feasibility LPs. The objective includes
the return coefficient before the endpoint scan.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset ATSP.Path ATSP.Path.Rooted Prices Network ATSP.Scaled Deletion
open ATSP.Prices.Compact (Point)

variable {V : Type} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {hx : PathFeasible s t x} {R : Finset V} {p : Point V}
    {P : ReturnPlan hx R} {μ b : ℚ} {vs : List V} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {Y : Region V → ℚ}
    {T : Path.Table x (Compact.prices p {s,t})}
    {full : ∀ i, i ∈ vs} {g : Fin n → Local.Lines}

def viaPackage {o : Bool} {nodes : Fin n → Node (directed o hx) Y}
    {control : Control nodes (seed P)} {rates : Fin n → Local.Line} {pattern : Finset ℚ}
    {σ τ : ℚ} (hy : Y = Rooted.prices x R (Compact.prices p {s,t})) (hr : Representatives x R)
    (H : System (terminals s t) (arcCost c) x (Compact.prices p {s,t}) π)
    (a : Ordered.Package control pattern σ τ rates) (hl : 2 ≤ σ)
    (hb : σ * coefficient full T R + (∑ i, Local.evalAt (rates i) pattern σ) ≤
      μ * coefficient full T R + b * unpaidTotal P (Compact.prices p {s,t})) :
    Paid full T P μ b := by
  subst Y
  exact fromPackage hr H a hl hb

variable {f : Fin n → Node (subdivide s t x) Y} {F : Control f (seed P)}
    (solver : Gate.Oracle (Option V)) (hy : Y = Rooted.prices x R (Compact.prices p {s,t}))

def atTest (hr : Representatives x R)
    (H : System (terminals s t) (arcCost c) x (Compact.prices p {s,t}) π)
    (rates : ∀ i, Local.GenericPriced F i (g i)) {q : Scale.Test}
    (hq : q ∈ Scale.tests (Local.thresholds F)) (o : Bool)
    (hb : q.1 * coefficient full T R + (∑ i, Local.evaluate (g i) (Local.thresholds F) q o) ≤
      μ * coefficient full T R + b * unpaidTotal P (Compact.prices p {s,t})) :
    Paid full T P μ b := by
  have nn : ∀ A, 0 ≤ Y A := by rw [hy]; exact Rooted.nonneg H.nonneg x R
  have sys : System 0 (arcCost (tollMetric Y nn)) (subdivide s t x) Y (halfPrice Y) := by
    subst Y
    exact Rooted.system hx H R
  have edge : markedEdge x R p s t = toll Y := by rw [hy,markedEdge_eq]
  let le := (Scale.mem_tests hq).1
  cases o with
  | false =>
    let factory : Ordered.Factory F (fun i Q => g i Q false) := Gate.factory (F := F) (r := fun i Q => g i Q false)
      solver (enlarged_full full) edge sys (fun i => (rates i).direct)
    exact viaPackage (o := false) hy hr H (factory (Local.valid_pattern hq)) le hb
  | true =>
    let mirror := fun i => Ordered.mirror_spec (f i)
    let back := Local.reverseControl F (g := Ordered.mirror ∘ f) mirror
    let factory : Ordered.Factory back (fun i Q => g i Q true) := Gate.factory (F := back) (r := fun i Q => g i Q true)
      solver (enlarged_full full) edge (Local.reverse_system sys F.feasible)
      (fun i => (rates i).reverse (g := Ordered.mirror ∘ f) mirror sys)
    exact viaPackage (o := true) hy hr H (factory
      (Local.rev_pattern (g := Ordered.mirror ∘ f) mirror hq)) le hb

def chooseTest (hr : Representatives x R)
    (H : System (terminals s t) (arcCost c) x (Compact.prices p {s,t}) π)
    (rates : ∀ i, Local.GenericPriced F i (g i))
    (ok : ∃ q ∈ Scale.tests (Local.thresholds F), ∃ o,
      q.1 * coefficient full T R + (∑ i, Local.evaluate (g i) (Local.thresholds F) q o) ≤
      μ * coefficient full T R + b * unpaidTotal P (Compact.prices p {s,t})) :
    Paid full T P μ b := by
  let score := fun q : Scale.Test => fun o => q.1 * coefficient full T R +
    ∑ i, Local.evaluate (g i) (Local.thresholds F) q o
  let w := Scale.search (Local.thresholds F) score
  have hw := Scale.search_spec (Local.thresholds F) score
  refine atTest solver hy hr H rates hw.1 w.2 ?_
  obtain ⟨q,hq,o,le⟩ := ok
  exact (hw.2 q hq o).trans le

end ATSP.Runtime.Return
