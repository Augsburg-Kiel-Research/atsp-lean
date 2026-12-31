/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimePass
public import ATSP.Runtime.ReturnTimeCoverage

/-! # Local endpoint choices and selected exit or entrance masses -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Prices Prices.Compact Finset

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t v : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))}
    {p : ∀ u, Point (Fin (n u))}

abbrev outPeak (feas : ∀ u, PathFeasible (s u) (t u) (x u))
    (hn : ∀ u A, 0 ≤ prices (p u) {s u,t u} A) :=
  fun u => Return.exitPeak (finOrder (n u)).full (feas u) (metricOf x hn u)

abbrev inPeak (feas : ∀ u, PathFeasible (s u) (t u) (x u))
    (hn : ∀ u A, 0 ≤ prices (p u) {s u,t u} A) :=
  fun u => Return.entryPeak (finOrder (n u)).full (feas u) (metricOf x hn u)

abbrev backChoice {feas : ∀ u, PathFeasible (s u) (t u) (x u)}
    (hn : ∀ u A, 0 ≤ prices (p u) {s u,t u} A) (l : ∀ u, Exits (feas u) (v u) → ℚ) :=
  fun u => Return.outTrial (finOrder (n u)).full (feas u) (p u) (metricOf x hn u)
    2.807 (inPeak feas hn u) (v u) (l u)

abbrev frontChoice {feas : ∀ u, PathFeasible (s u) (t u) (x u)}
    (hn : ∀ u A, 0 ≤ prices (p u) {s u,t u} A) (l : ∀ u, Entrances (feas u) (v u) → ℚ) :=
  fun u => Return.inTrial (finOrder (n u)).full (feas u) (p u) (metricOf x hn u)
    2.807 (outPeak feas hn u) (v u) (l u)

namespace Core
variable (z : Core e x p s t)
    {feas : ∀ u, PathFeasible (s u) (t u) (x u)}
    (hn : ∀ u A, 0 ≤ prices (p u) {s u,t u} A)
include z

theorem half :
    Query e (vertexOf x v) (fun u i => Return.half (p u) {s u,t u} i.val) := by
  constructor
  intro Γ S _ g r i hg hi
  exact half_time (v := fun y => (i y).val) (z.base r hg).book hi

theorem backScores {l : ∀ u, Exits (feas u) (v u) → ℚ}
    (hv : Runs e (fun u => (v u).val)) (hl : Query e (exitOf feas v) l) :
    Scores e (fun u => Return.exits (List.finRange (n u)) (feas u) (v u))
      (fun u => Return.internal (List.finRange (n u)) (x u) (v u))
      (exitOf feas v) (vertexOf x v) (fun _ i => i.val.1)
      (fun u => Return.exitWeight (feas u) (v u)) (fun u => metricOf x hn u (v u)) l
      (fun u i => Return.half (p u) {s u,t u} i.val) (fun _ => 2.807)
      (fun u => inPeak feas hn u (v u)) :=
  ⟨exits_time feas z.graph hv z.stop,internal_time z.graph hv,
    fun _ => (port_inj _).comp Subtype.val_injective,fun _ _ => rfl,
    z.exitMass feas hv,z.cost hn hv,hl,z.half,.const _,z.entryPeak feas hn hv⟩

theorem frontScores {l : ∀ u, Entrances (feas u) (v u) → ℚ}
    (hv : Runs e (fun u => (v u).val)) (hl : Query e (entryOf feas v) l) :
    Scores e (fun u => Return.entrances (List.finRange (n u)) (feas u) (v u))
      (fun u => Return.internal (List.finRange (n u)) (x u) (v u))
      (entryOf feas v) (vertexOf x v) (fun _ i => i.val.1)
      (fun u => Return.entryWeight (feas u) (v u))
      (fun u => reverseMetric (metricOf x hn u (v u))) l
      (fun u i => Return.half (p u) {s u,t u} i.val) (fun _ => 2.807)
      (fun u => outPeak feas hn u (v u)) := by
  refine ⟨entrances_time feas z.graph hv z.start,internal_time z.graph hv,
    fun _ => (port_inj _).comp Subtype.val_injective,fun _ _ => rfl,
    z.entryMass feas hv,?_,hl,z.half,.const _,z.exitPeak feas hn hv⟩
  constructor
  intro Γ S _ g r i hg hi
  exact (z.cost hn hv).run r (fun y => (i y).swap) hg (hi.snd.pair hi.fst)

theorem backDecision {l : ∀ u, Exits (feas u) (v u) → ℚ}
    (hv : Runs e (fun u => (v u).val)) (hl : Query e (exitOf feas v) l) :
    Runs e (fun u => (port (backChoice hn l u).label.val,(backChoice hn l u).stop.val.val)) ∧
    Query e (exitOf feas v) (fun u => (backChoice hn l u).portions (backChoice hn l u).label) := by
  have h := z.backScores hn hv hl
  have f := fun u => Return.exits_full (finOrder (n u)).full (feas u) (v u)
  have k := fun u => Return.internal_full (finOrder (n u)).full (x u) (v u)
  have ne := fun u => (exitPorts (feas u) (v u)).trim.nonempty
  have c := h.chosen f k ne
  exact ⟨c,h.allocation f k ne (i := fun u => (backChoice hn l u).label) c.fst⟩

theorem frontDecision {l : ∀ u, Entrances (feas u) (v u) → ℚ}
    (hv : Runs e (fun u => (v u).val)) (hl : Query e (entryOf feas v) l) :
    Runs e (fun u => (port (frontChoice hn l u).label.val,(frontChoice hn l u).stop.val.val)) ∧
    Query e (entryOf feas v) (fun u => (frontChoice hn l u).portions (frontChoice hn l u).label) := by
  have h := z.frontScores hn hv hl
  have f := fun u => Return.entrances_full (finOrder (n u)).full (feas u) (v u)
  have k := fun u => Return.internal_full (finOrder (n u)).full (x u) (v u)
  have ne := fun u => (entryPorts (feas u) (v u)).trim.nonempty
  have c := h.chosen f k ne
  exact ⟨c,h.allocation f k ne (i := fun u => (frontChoice hn l u).label) c.fst⟩

end Core
end ATSP.Runtime.ReturnTime
