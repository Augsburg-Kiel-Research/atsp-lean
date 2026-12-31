/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.SolveTour
public import ATSP.Cover.Routes
import Mathlib.Tactic.Linarith

/-! # The finite-size estimate for the actual rounded seeded tour

The initial LP answer is shared between the search for the seed and
the adaptive deletion procedure. The computation can start its seed
at a vertex different from the root of the final Hamiltonian tour.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000
@[expose] public section
namespace ATSP.Runtime
open Finset ATSP.Path Cover Cover.Marks Network Cslib.Algorithms.Lean.TSP
open ATSP.Prices.Compact (prices)

theorem refined_estimate {n : ℕ} (hn : 64 ≤ n) {C K P A W : ℚ}
    (hA : 0 ≤ A) (hP : P ≤ K)
    (save : saving n P ≤ 3585/1000 * A - W)
    (cost : C ≤ W + (207907096/100000000 * P + (717/200+4/100000000) * (P-A))) :
    C ≤ coefficient n * K := by
  rw [from_64 hn]
  have pos : 0 ≤ improved n := by
    have h : (64 : ℚ) ≤ n := by exact_mod_cast hn
    unfold improved
    rw [sub_nonneg,div_le_iff₀ (by linarith : 0 < (n : ℚ))]
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left hP pos)
  unfold saving at save
  unfold improved
  linarith only [hA,save,cost]

variable {V : Type} [DecidableEq V] [Fintype V] [BoxLP.Order V] {r : V}
    {L : List V} {c : DirectedMetric V} {E : BoxLP.Enumeration}
    {gen : Pivot.Generator V} {full : ∀ i, i ∈ L}

theorem Retain.Plan.refined {u : V} {l : List V}
    (t : Retain.Plan gen E r L full c (u :: l).toFinset)
    (hn : 64 ≤ Fintype.card V) (w : SupportWalk t.a.1 u u l)
    (len : l.length ≤ 3 * Fintype.card V)
    (save : saving (Fintype.card V) (∑ R, prices t.a.2 {r} R) ≤
      3585 / 1000 * covered Subtype.val (prices t.a.2 {r}) (u :: l).toFinset -
        charge c.cost u l) :
    Guarantee c r (t.seededTour t.maker u l) (coefficient (Fintype.card V)) := by
  obtain ⟨ham,cost⟩ := t.seeded_estimate t.maker rfl w len
  have ha := covered_nonneg t.valid.sys.nonneg (fun R => R.val) (u :: l).toFinset
  rw [t.total] at save
  exact ⟨ham,fun y hy => refined_estimate hn ha (t.optimal y hy) save cost⟩

def Retain.withSeed (E : BoxLP.Enumeration) (full : ∀ i, i ∈ L)
    (c : DirectedMetric V) (r : V) (a : Initial.Output V)
    (eq : Initial.run E {r} 0 c = some a) (u : V) (l : List V) :=
  let t := fromInitial (Pivot.adequate (BoxLP.correct E)) E r full c
    (show (u :: l).toFinset.Nonempty from ⟨u,List.mem_toFinset.mpr List.mem_cons_self⟩) a eq
  t.seededTour t.maker u l

theorem Retain.withSeed_spec (E : BoxLP.Enumeration) (full : ∀ i, i ∈ L)
    (c : DirectedMetric V) (r : V) (a : Initial.Output V)
    (eq : Initial.run E {r} 0 c = some a) (u : V) (l : List V)
    (hn : 64 ≤ Fintype.card V) (w : SupportWalk a.1 u u l)
    (len : l.length ≤ 3 * Fintype.card V)
    (save : saving (Fintype.card V) (∑ R, prices a.2 {r} R) ≤
      3585 / 1000 * covered Subtype.val (prices a.2 {r}) (u :: l).toFinset -
        charge c.cost u l) :
    Guarantee c r (withSeed E full c r a eq u l) (coefficient (Fintype.card V)) := by
  let t := fromInitial (Pivot.adequate (BoxLP.correct E)) E r full c
    (show (u :: l).toFinset.Nonempty from ⟨u,List.mem_toFinset.mpr List.mem_cons_self⟩) a eq
  exact t.refined hn w len save

end ATSP.Runtime
