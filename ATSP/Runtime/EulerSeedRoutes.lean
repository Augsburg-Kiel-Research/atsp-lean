/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerSeedPieces
public import ATSP.Runtime.EulerRegions

/-! # Constructing the full family of interval paths used for the seed -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000
@[expose] public section
namespace ATSP.Runtime.SeedRoutes
open ATSP.Machine Pricing Reach EulerPaths Prices.Compact

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {L : ∀ t, List (Fin (n t))} {x : ∀ t, Amount (Fin (n t))}
    {B : ∀ t, Finset (Fin (n t))} {p : ∀ t, Point (Fin (n t))}
    {u v : ∀ t, Fin (n t)}

theorem shores_time (ho : HasOrder e L) (hp : HasHeights e p) (hb : HasVertices e B) :
    HasShores e (fun t => shores (p t) (B t) (L t)) := by
  refine Scan.append (positive_time ho hp hb) (ho.mapTo (J := fun t => Finset (Fin (n t)))
    (fun _ i => {i}) (fun t => pack (vertex (n t))) ?_)
  have h : HasVertices (read L e (fun t => vertex (n t))) (fun _ => ∅) :=
    HasSet.empty (e := read L e (fun t => vertex (n t))) (a := fun q => vertex (n q.w))
  exact h.insert (i := fun q => q.item) (Runs.item _ _ _)

theorem vertices_time (ho : HasOrder e L) (hx : HasGraph e x) (hp : HasHeights e p)
    (hb : HasVertices e B) (hu : Runs e (fun t => (u t).val))
    (hv : Runs e (fun t => (v t).val)) :
    HasOrder e (fun t => vertices (x t) (p t) (B t) (L t) (u t) (v t)) := by
  have hd := Pricing.vertices hx.fst
  exact Scan.cons (i := u) (normalize_time ho hx hd hu (zero_time ho hx hd hu hv)
    (shores_time ho hp hb)) hu

theorem routes_time (ho : HasOrder e L) (hx : HasGraph e x) (hp : HasHeights e p)
    (hb : HasVertices e B) :
    Scan e (fun t => routes (x t) (p t) (B t) (L t)) (fun _ => routeCode) := by
  let pairs := fun t => (L t).product (L t)
  let code := fun t (a : Fin (n t) × Fin (n t)) => (a.1.val,a.2.val)
  have h := Runs.item pairs e code
  have a := vertices_time (e := read pairs e code) (L := fun t => L t.w)
    (x := fun t => x t.w) (p := fun t => p t.w) (B := fun t => B t.w)
    (u := fun t => t.item.1) (v := fun t => t.item.2)
    ho.capture hx.capture hp.capture hb.capture h.fst h.snd
  exact (all_pairs_time ho).bind (J := fun t => Fin (n t) × List (Fin (n t)))
    (fun t b => pieces (vertices (x t) (p t) (B t) (L t) b.1 b.2)) (fun _ => routeCode)
    (pieces_time a)

end ATSP.Runtime.SeedRoutes
