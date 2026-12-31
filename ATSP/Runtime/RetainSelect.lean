/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.RetainPlan
public import ATSP.Runtime.Generate
public import ATSP.Local.Selection
import Mathlib.Tactic.Linarith

/-! # The common endpoint scan from retained decisions

The output records the endpoint, the one-sided test and the orientation.
Both orientations use the same adjusted flows and the same stored decisions.
The scan needs only the supplied metric, vertex order and enumeration of
the LP coordinates.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Retain
open Finset Prices Deletion Rank Local ATSP.Path
open ATSP.Prices.Compact (prices)

variable {V : Type} [DecidableEq V] [Fintype V] [BoxLP.Order V] {S : Finset V} {r : V}
    {L : List V} {c : DirectedMetric V} {E : BoxLP.Enumeration}
    {gen : Pivot.Generator V} {full : ∀ i, i ∈ L}

def tourPlan (E : BoxLP.Enumeration) (r : V) (full : ∀ i, i ∈ L)
    (c : DirectedMetric V) (hs : S.Nonempty) :
    Plan (Pivot.generate (BoxLP.solver E)) E r L full c S :=
  compute (Pivot.adequate (BoxLP.correct E)) E r full c hs

namespace Plan
variable (t : Plan gen E r L full c S)

def bill (q : Scale.Test) (o : Bool) : ℚ :=
  ∑ i, evaluate (t.fees i) (thresholds t.G) q o

def endpoint (K : ℚ) : Scale.Test × Bool :=
  Local.winner (thresholds t.G) t.fees K

theorem scans : 1 + (Scale.candidates (thresholds t.G)).length ≤ 2 + 4*t.n :=
  scan_count t.G

theorem minimal (K : ℚ) :
    let w := t.endpoint K
    w.1 ∈ Scale.tests (thresholds t.G) ∧
      ∀ q ∈ Scale.tests (thresholds t.G), ∀ o, w.1.1*K + t.bill w.1 w.2 ≤ q.1*K + t.bill q o :=
  Scale.search_spec (thresholds t.G) (fun q o => q.1*K + t.bill q o)

theorem bound {K : ℚ} (hk : 0 ≤ K) :
    let w := t.endpoint K
    w.1.1*K + t.bill w.1 w.2 ≤ 207907096/100000000 * K +
      (717/200+4/100000000)*((∑ R, prices t.a.2 {r} R) - paid (prices t.a.2 {r}) S) := by
  obtain ⟨q,hq,o,le⟩ := Local.select t.valid.sys t.stable t.fees_spec hk
  exact ((t.minimal K).2 q hq o).trans le

/-- The selected orientation is the very one whose price won the scan. -/
theorem oriented {q : Scale.Test} (hq : q ∈ Scale.tests (thresholds t.G)) (o : Bool) :
    Rooted.Selected (if o then rev t.a.1 else t.a.1) (prices t.a.2 {r}) S q.1 (t.bill q o) := by
  cases o
  · obtain ⟨D,a,hp,hc,le⟩ := Local.collection (r := fun i Q => t.fees i Q false)
      (valid_pattern hq) t.valid.sys (fun i => (t.fees_spec i).generic.direct)
    exact ⟨t.n,t.f,t.G,_,D,a,hc,fun _ s hs => s.uniform hp t.valid.sys hs,
      sum_le_sum (fun i _ => le i)⟩
  · choose g m using fun i => mirror_node t.valid.sys t.G.feasible (t.f i)
    obtain ⟨D,a,hp,hc,le⟩ := Local.collection (r := fun i Q => t.fees i Q true)
      (rev_pattern m hq) (reverse_system t.valid.sys t.G.feasible)
      (fun i => (t.fees_spec i).generic.reverse m t.valid.sys)
    exact ⟨t.n,g,reverseControl t.G m,_,D,a,hc,
      fun _ s hs => s.uniform hp (reverse_system t.valid.sys t.G.feasible) hs,
      sum_le_sum (fun i _ => le i)⟩

theorem selected (K : ℚ) :
    let w := t.endpoint K
    2 ≤ w.1.1 ∧ Rooted.Selected (if w.2 then rev t.a.1 else t.a.1)
      (prices t.a.2 {r}) S w.1.1 (t.bill w.1 w.2) :=
  ⟨(Scale.mem_tests (t.minimal K).1).1,t.oriented (t.minimal K).1 _⟩

def optimum := price c.cost t.a.1

theorem total : (∑ R, prices t.a.2 {r} R) = t.optimum := by
  simpa [Prices.value,arc_price,optimum] using t.valid.sys.total

theorem optimum_nonneg : 0 ≤ t.optimum :=
  t.total ▸ sum_nonneg (fun R _ => t.valid.sys.nonneg R)

theorem tour_bound :
    let w := t.endpoint t.optimum
    w.1.1*t.optimum + t.bill w.1 w.2 ≤ 5664071/1000000 * t.optimum := by
  have hb := t.bound t.optimum_nonneg
  dsimp only at hb ⊢
  rw [t.total,← Sparse.collected_eq] at hb
  have hp : 0 ≤ Sparse.collected t.a.2 {r} S := by
    refine sum_nonneg fun R _ => ?_
    unfold Cover.Marks.met
    split
    · exact le_rfl
    · exact t.valid.sys.nonneg R
  linarith only [hb,hp]

end Plan

end ATSP.Runtime.Retain
