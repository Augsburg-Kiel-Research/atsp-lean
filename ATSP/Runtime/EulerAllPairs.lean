/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerSparse
public import ATSP.Runtime.ReachTime

/-! # The ordered list of pairs in a vertex enumeration -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 350000
@[expose] public section
namespace ATSP.Runtime.EulerPaths
open ATSP.Machine Pricing Paths Prices.Compact

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {L : ∀ u, List (Fin (n u))} {x : ∀ u, Amount (Fin (n u))}
    {D S B : ∀ u, Finset (Fin (n u))} {p : ∀ u, Point (Fin (n u))}
    {s t : ∀ u, Fin (n u)}

theorem all_pairs_time (ho : Scan e L (fun u => vertex (n u))) :
    Scan e (fun u => (L u).product (L u)) (fun _ q => (q.1.val,q.2.val)) := by
  refine ho.bind (fun u i => (L u).map fun j => (i,j)) (fun _ q => (q.1.val,q.2.val)) ?_
  have hi := Runs.item L e (fun u => vertex (n u))
  have hl : Scan (read L e (fun u => vertex (n u))) (fun q => L q.w)
      (fun q => vertex (n q.w)) := ho.capture
  exact hl.mapTo (fun q j => (q.item,j)) (fun _ q => (q.1.val,q.2.val))
    (hi.capture.pair (Runs.item _ _ _))

end ATSP.Runtime.EulerPaths
