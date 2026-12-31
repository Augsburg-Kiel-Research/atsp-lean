/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PathAvoid
public import ATSP.Runtime.PathRegions

/-! # Computing the two paths and the price comparison in Lemma 13 -/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
@[expose] public section
namespace ATSP.Runtime.PathPack
open ATSP.Path Prices Prices.Compact

variable {V : Type} [Fintype V] [DecidableEq V] [o : BoxLP.Order V]

def run (c : DirectedMetric V) (s t : V) :
    Option (Initial.Output V × (Fin 2 → List V)) := do
  let a ← Initial.run BoxLP.standard {s,t} (terminals s t) c
  return (a,paths o a.1 s t a.2)

theorem run_spec (c : DirectedMetric V) {s t : V} (hst : s ≠ t) :
    ∃ (x : Amount V) (p : Point V) (L : Fin 2 → List V),
      run c s t = some ((x,p),L) ∧ PathFeasible s t x ∧
      (∀ y, PathFeasible s t y → price c.cost x ≤ price c.cost y) ∧
      let Y := prices p {s,t}
      let π := p.π
      System (terminals s t) (arcCost c) x Y π ∧
      (∑ S, Y S) - (π t - π s) = price c.cost x ∧
      (∀ i j, 0 < x (i,j) → c.cost i j = toll Y i j + potential Y π j - potential Y π i) ∧
      Pair x Y L ∧ 2 * (π t - π s) ≤ metPrice Y L ∧
      metPrice Y L = Network.charge (toll Y) s (L 0) + Network.charge (toll Y) s (L 1) ∧
      metPrice Y L ≤ ∑ S, Y S := by
  obtain ⟨a,he,hv,hx,hmin⟩ := Initial.path BoxLP.standard c hst
  obtain ⟨hp,ha⟩ := avoiding hst he
  have H := hv.sys
  have pair := paths_spec o hx H ha
  exact ⟨a.1,a.2,paths o a.1 s t a.2,by simp [run,he],hx,hmin,H,hp,
    fun _ _ => arc_cost H,pair,pair.lower H,pair.total_toll H.nonneg,pair.covered H.nonneg⟩

end ATSP.Runtime.PathPack
