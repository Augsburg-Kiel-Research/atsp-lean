/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerSeedFirst
public import ATSP.Runtime.EulerSeedTrial

/-! # Nested ordered searches for a closed walk satisfying the saving inequality -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
@[expose] public section
namespace ATSP.Runtime.SeedSearch
open ATSP.Machine Pricing Reach Prices.Compact SeedRoutes

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {B : ∀ t, Finset (Fin (n t))} {p : ∀ t, Point (Fin (n t))}
    {c : ∀ t, DirectedMetric (Fin (n t))} {x : ∀ t, Amount (Fin (n t))}
    {L : ∀ t, List (Walk (Fin (n t)))} {r : ∀ t, Fin (n t)}
    {a b : ∀ t, Walk (Fin (n t))}

private theorem third_time (hx : HasGraph e x) (hp : HasHeights e p) (hB : HasVertices e B)
    (hc : Runs e (fun t => MetricTape.entries (c t))) (hL : Scan e L (fun _ => routeCode))
    (ha : Runs e (fun t => routeCode (a t))) (hb : Runs e (fun t => routeCode (b t))) :
    Runs e (fun t => (((a t).1,[]) :: L t).findSome?
      (trial (x t) (p t) (B t) (c t) (a t) (b t)) |>.map routeCode) := by
  let l := fun t => ((a t).1,[]) :: L t
  have h : Scan e l (fun _ => routeCode) :=
    hL.cons (i := fun t => ((a t).1,[])) (ha.fst.pair (.const []))
  refine h.findSome (J := fun t => Walk (Fin (n t)))
    (fun t => trial (x t) (p t) (B t) (c t) (a t) (b t)) (fun _ => routeCode) ?_
  exact trial_time (e := read l e (fun _ => routeCode))
    (x := fun u => x u.w) (p := fun u => p u.w) (B := fun u => B u.w)
    (c := fun u => c u.w) (a := fun u => a u.w) (b := fun u => b u.w) (d := fun u => u.item)
    hx.capture hp.capture hB.capture hc.capture ha.capture hb.capture (Runs.item _ _ _)

private theorem second_time (hx : HasGraph e x) (hp : HasHeights e p) (hB : HasVertices e B)
    (hc : Runs e (fun t => MetricTape.entries (c t))) (hL : Scan e L (fun _ => routeCode))
    (ha : Runs e (fun t => routeCode (a t))) :
    Runs e (fun t => ((L t).findSome? fun b => (((a t).1,[]) :: L t).findSome?
      (trial (x t) (p t) (B t) (c t) (a t) b)).map routeCode) := by
  refine hL.findSome (J := fun t => Walk (Fin (n t)))
    (fun t b => (((a t).1,[]) :: L t).findSome?
      (trial (x t) (p t) (B t) (c t) (a t) b)) (fun _ => routeCode) ?_
  exact third_time (e := read L e (fun _ => routeCode))
    (x := fun u => x u.w) (p := fun u => p u.w) (B := fun u => B u.w) (L := fun u => L u.w)
    (c := fun u => c u.w) (a := fun u => a u.w) (b := fun u => u.item)
    hx.capture hp.capture hB.capture hc.capture hL.capture ha.capture (Runs.item _ _ _)

theorem scan_time (hx : HasGraph e x) (hp : HasHeights e p) (hB : HasVertices e B)
    (hc : Runs e (fun t => MetricTape.entries (c t))) (hL : Scan e L (fun _ => routeCode)) :
    Runs e (fun t => (scan (x t) (p t) (B t) (c t) (L t)).map routeCode) := by
  refine hL.findSome (J := fun t => Walk (Fin (n t)))
    (fun t a => (L t).findSome? fun b => ((a.1,[]) :: L t).findSome?
      (trial (x t) (p t) (B t) (c t) a b)) (fun _ => routeCode) ?_
  exact second_time (e := read L e (fun _ => routeCode))
    (x := fun u => x u.w) (p := fun u => p u.w) (B := fun u => B u.w) (L := fun u => L u.w)
    (c := fun u => c u.w) (a := fun u => u.item)
    hx.capture hp.capture hB.capture hc.capture hL.capture (Runs.item _ _ _)

theorem select_time (hx : HasGraph e x) (hp : HasHeights e p) (hB : HasVertices e B)
    (hc : Runs e (fun t => MetricTape.entries (c t))) (hL : Scan e L (fun _ => routeCode))
    (hr : Runs e (fun t => (r t).val)) :
    Runs e (fun t => routeCode (select (x t) (p t) (B t) (c t) (L t) (r t))) := by
  refine ((scan_time hx hp hB hc hL).getD (hr.pair (.const []))).congr ?_
  intro t
  unfold select
  cases scan (x t) (p t) (B t) (c t) (L t) <;> rfl

theorem ordered_time {A : ∀ t, List (Fin (n t))} (ho : HasOrder e A)
    (hx : HasGraph e x) (hp : HasHeights e p) (hc : Runs e (fun t => MetricTape.entries (c t)))
    (hr : Runs e (fun t => (r t).val)) :
    Runs e (fun t => routeCode (select (x t) (p t) {r t} (c t)
      (SeedRoutes.routes (x t) (p t) {r t} (A t)) (r t))) := by
  have h : HasVertices e (fun _ => ∅) := HasSet.empty (a := fun t => vertex (n t))
  have hs : HasVertices e (fun t => {r t}) := h.insert (i := r) hr
  exact select_time (r := r) hx hp hs hc (routes_time ho hx hp hs) hr

end ATSP.Runtime.SeedSearch
