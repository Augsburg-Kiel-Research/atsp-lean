/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.AssignmentTimeIteration
public import ATSP.Runtime.DPBinary

/-! # Binary polynomial time for the logarithmic tour algorithm

The machine works for every numbered directed metric. Its input gives
the root, the dimension and the rational matrix. Each round generates
its own assignment instance, runs cost scaling, reads the permutation
and identifies the vertices to retain. The answer lists the internal
vertices after Euler traversal and shortcutting. -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Halving
open ATSP.Machine

def tour : DP.Tours := fun _ c r => logarithmicTour (fun i => List.mem_finRange i) c r

theorem tour_time : DP.TourTime tour := by
  rw [DP.tour_time_iff]
  let e := fun x : DP.TourCase => MetricTape.tourRecord x.2.2 x.2.1
  let c := fun x : DP.TourCase => x.2.2
  let k := fun x : DP.TourCase => Nat.log 2 x.1
  have h := Runs.input e
  have hn : Runs e (fun x => x.1) := h.fst
  have hc : Runs e (fun x => MetricTape.entries (c x)) := h.snd.fst
  have hr : Runs e (fun x => x.2.1.val) := h.snd.snd
  have ho : Runs e (fun x => (order x.1).items.map (DP.label x.1)) :=
    (Runs.congr (DP.fin_range hn) fun _ => by rw [order_items]; rfl)
  have he : Runs e (fun x => (chain (c x) Finset.univ (k x)).map
      (Prod.map (DP.label x.1) (DP.label x.1))) :=
    chain_time hn hc (log_time hn)
  apply (EulerStack.shortcut_time hr hr (EulerStack.run_time ho hr he)).congr
  intro x
  change shortcut (DP.label x.1 x.2.1) (DP.label x.1 x.2.1)
    (EulerStack.run _ (DP.label x.1 x.2.1) _) = _
  rw [EulerStack.run_map,EulerStack.shortcut_map,tally_chain]
  unfold k
  rw [show Nat.log 2 x.1 = Nat.log 2 (Fintype.card (Fin x.1)) by simp]
  rfl

theorem binary :
    MetricTape.Binary (fun x : DP.TourCase => MetricTape.tour x.2.2 x.2.1)
      (fun x => MetricTape.answer (tour x.1 x.2.2 x.2.1)) ∧
    ∀ x : DP.TourCase,
      Cover.Guarantee x.2.2 x.2.1 (tour x.1 x.2.2 x.2.1) (Nat.log 2 x.1) := by
  refine ⟨MetricTape.tour_time (Ω := DP.TourCase) (n := fun x => x.1) (c := fun x => x.2.2)
    (s := fun x => x.2.1) (l := fun x => tour x.1 x.2.2 x.2.1)
    ((DP.tour_time_iff _).mp tour_time),?_⟩
  intro x
  simpa only [Fintype.card_fin,tour] using
    logarithmicTour_spec (fun i => List.mem_finRange i) x.2.2 x.2.1

end ATSP.Runtime.Halving
