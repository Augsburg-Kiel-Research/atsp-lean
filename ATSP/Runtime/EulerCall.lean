/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerReverse
public import ATSP.Runtime.VisitStep

/-! # The high-load decision in both directions of the current block -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
@[expose] public section
namespace ATSP.Runtime.Process.Journal
open ATSP.Machine Pricing Reach Prices.Compact EulerPaths

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {L : ∀ u, List (Fin (n u))} {x φ : ∀ u, Amount (Fin (n u))}
    {T B : ∀ u, Finset (Fin (n u))} {p : ∀ u, Point (Fin (n u))}
    {r : ∀ u, Fin (n u)} {b : Ω → Bool}

theorem needs_time (hr : Runs e (fun u => (r u).val))
    (ho : HasOrder e L) (hx : HasGraph e x) (hφ : HasGraph e φ)
    (ht : HasVertices e T) (hb : Runs e (fun u => ledger (p u) (B u))) :
    Runs e (fun u => Paths.needs (L u) (x u) (φ u) (T u) (Sparse.edge (p u) (B u))) := by
  have d := incoming_time hφ ht
  have y := outgoing_time hφ ht
  have level := EulerPaths.level_time (p := p) (B := B) ho hx ht hb hr
  exact ((((Runs.const 0).lt level).and ((Runs.const 0).lt d)).and
    (y.lt (.const (1/2)))).and (expensive_time d y)

theorem call_time (hr : Runs e (fun u => (r u).val))
    (ho : HasOrder e L) (hx : HasGraph e x) (hφ : HasGraph e φ)
    (ht : HasVertices e T) (hb : Runs e (fun u => ledger (p u) (B u))) (h : Runs e b) :
    Runs e (fun u => call (L u) (x u) (φ u) (T u) (Sparse.edge (p u) (B u)) (b u)) :=
  h.and ((needs_time (p := p) (B := B) hr ho hx hφ ht hb).or
    (needs_time (p := p) (B := B) hr ho (transpose_time hx)
      (transpose_time (difference_time hx hφ)) ht hb))

end ATSP.Runtime.Process.Journal
