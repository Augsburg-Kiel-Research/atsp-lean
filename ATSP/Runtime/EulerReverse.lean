/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerDiameter

/-! # Reversing the primal flow and computing the complementary flow -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.EulerPaths
open ATSP.Machine Pricing Reach Rank

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x y : ∀ u, Amount (Fin (n u))}

theorem transpose_time (hx : HasGraph e x) : HasGraph e (fun u => rev (x u)) := by
  let ys := fun u => (List.finRange (n u)).product (List.finRange (n u))
  have i := Runs.item ys e (fun _ => arc)
  have h := Reach.flow_time (e := read ys e (fun _ => arc))
    (a := fun q => x q.w) (u := fun q => q.item.2) (v := fun q => q.item.1)
    hx.capture i.snd i.fst
  exact hx.fst.pair ((all_pairs_time (fin_order hx.fst)).map (fun u => rev (x u)) h)

theorem difference_time (hx : HasGraph e x) (hy : HasGraph e y) :
    HasGraph e (fun u => x u - y u) := by
  let ys := fun u => (List.finRange (n u)).product (List.finRange (n u))
  have i := Runs.item ys e (fun _ => arc)
  have h (z : ∀ u, Amount (Fin (n u))) (hz : HasGraph e z) :=
    Reach.flow_time (e := read ys e (fun _ => arc)) (a := fun q => z q.w)
      (u := fun q => q.item.1) (v := fun q => q.item.2) hz.capture i.fst i.snd
  exact hx.fst.pair ((all_pairs_time (fin_order hx.fst)).map (fun u => x u - y u)
    ((h x hx).sub (h y hy)))

end ATSP.Runtime.EulerPaths
