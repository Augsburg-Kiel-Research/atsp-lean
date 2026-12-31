/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.DPSubset
public import ATSP.Runtime.DPIteration

/-! # A uniform polynomial-time reduction from prescribed paths to tours

For fixed rational parameters, one machine works for all input dimensions.
It constructs the submatrices, runs the same tour machine for each call and
returns the internal vertices of a path. The output comparison applies to
every spanning walk, including walks of zero cost. -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.DP
open ATSP.Reduction ATSP.Machine

open Turing.MultiTapeTM

def solve (tour : Tours) (α ε : ℚ) {n : ℕ} (c : DirectedMetric (Fin n)) (s t : Fin n) :=
  indexedPath c (restrict tour n c) α ε s t

variable {tour : Tours} {α ε : ℚ}

theorem solve_spec (ho : TourApprox α tour) (ha : 1 ≤ α) (he : 0 < ε)
    {n : ℕ} (c : DirectedMetric (Fin n)) {s t : Fin n} (hs : s ≠ t) :
    Guarantee c s t (α+ε) (solve tour α ε c s t) :=
  algorithm_of_tours hs ha he (restrict_spec ho c) Function.surjective_id

theorem solve_time (ht : TourTime tour) (ho : TourApprox α tour) (ha : 1 ≤ α) (he : 0 < ε)
    {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {c : ∀ x, DirectedMetric (Fin (n x))} {s t : ∀ x, Fin (n x)}
    (hn : Runs e n) (hc : Runs e (fun x => MetricTape.entries (c x)))
    (hs : Runs e (fun x => (s x).val)) (hu : Runs e (fun x => (t x).val)) :
    Runs e (fun x => (solve tour α ε (c x) (s x) (t x)).map Fin.val) :=
  indexed_time (subtime ht) hn hc ha he (fun x => restrict_spec ho (c x)) hs hu

theorem transfer (ht : TourTime tour) (ho : TourApprox α tour) (ha : 1 ≤ α) (he : 0 < ε) :
    ∃ g : PathInput → List ℕ, ComputableInPolyTime g code code ∧
      ∀ (n : ℕ) (c : DirectedMetric (Fin n)) (s t : Fin n), s ≠ t →
        ∃ l, g (n,MetricTape.entries c,s.val,t.val) = l.map Fin.val ∧
          Guarantee c s t (α+ε) l := by
  let Ω := (n : ℕ) × (Fin n × Fin n) × DirectedMetric (Fin n)
  let e := fun x : Ω => (x.1,MetricTape.entries x.2.2,x.2.1.1.val,x.2.1.2.val)
  have h := Runs.input e
  obtain ⟨g,hg,hout⟩ := solve_time ht ho ha he (Ω := Ω) (n := fun x => x.1) (c := fun x => x.2.2)
    (s := fun x => x.2.1.1) (t := fun x => x.2.1.2)
    h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd
  exact ⟨g,hg,fun n c s t hs => ⟨_,hout ⟨n,(s,t),c⟩,solve_spec ho ha he c hs⟩⟩

end ATSP.Runtime.DP
