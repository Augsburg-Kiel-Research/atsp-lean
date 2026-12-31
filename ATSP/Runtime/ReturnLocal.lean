/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnMetric
public import ATSP.Runtime.ReturnChain

/-! # Local choices in the two directions of the component chain -/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 160000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset Path Prices Prices.Compact

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {vs : List V} {p : Point V} {hx : PathFeasible s t x} {R : Finset V}

def exitWeight (hx : PathFeasible s t x) (v : V) (a : Exits hx v) :=
  weight x v t (fun p => x p.swap) a.val

def entryWeight (hx : PathFeasible s t x) (v : V) (a : Entrances hx v) :=
  weight x v s x a.val

theorem exitWeight_eq (hx : PathFeasible s t x) (v : V) :
    exitWeight hx v = (exitPorts hx v).trim.mass := by
  funext a
  rw [exitWeight,weight_eq]
  rfl

theorem entryWeight_eq (hx : PathFeasible s t x) (v : V) :
    entryWeight hx v = (entryPorts hx v).trim.mass := by
  funext a
  rw [entryWeight,weight_eq]
  rfl

def exitMean (vs : List V) (hx : PathFeasible s t x) (d : Metrics x) (v : V)
    (i : component x v) :=
  ∑ a ∈ (exits vs hx v).toFinset, exitWeight hx v a * (d v).cost a.val.1 i

def entryMean (vs : List V) (hx : PathFeasible s t x) (d : Metrics x) (v : V)
    (i : component x v) :=
  ∑ a ∈ (entrances vs hx v).toFinset, entryWeight hx v a * (d v).cost i a.val.1

def highest (full : ∀ i, i ∈ vs) (x : Amount V) (v : V) (f : component x v → ℚ) :=
  f (maximize (internal_full full x v) ⟨v,self_component x v⟩ f)

theorem highest_spec (full : ∀ i, i ∈ vs) (x : Amount V) (v : V) (f : component x v → ℚ) :
    Peak f (highest full x v f) :=
  ⟨maximize_spec (internal_full full x v) ⟨v,self_component x v⟩ f,
    maximize (internal_full full x v) ⟨v,self_component x v⟩ f,rfl⟩

def exitPeak (full : ∀ i, i ∈ vs) (hx : PathFeasible s t x) (d : Metrics x) (v : V) :=
  highest full x v (exitMean vs hx d v)

def entryPeak (full : ∀ i, i ∈ vs) (hx : PathFeasible s t x) (d : Metrics x) (v : V) :=
  highest full x v (entryMean vs hx d v)

theorem peaks (full : ∀ i, i ∈ vs) (hx : PathFeasible s t x) (d : Metrics x) :
    Peaks hx d (exitPeak full hx d) (entryPeak full hx d) := by
  constructor
  · intro v
    have eq : exitMean vs hx d v = fun i => (exitPorts hx v).mean (fun u => (d v).cost u i) := by
      funext i
      rw [exitMean,set_eq (exits_full full hx v),exitWeight_eq,← Ports.trim_mean]
      rfl
    rw [← eq]
    exact highest_spec full _ _ _
  · intro v
    have eq : entryMean vs hx d v = fun i => (entryPorts hx v).mean ((d v).cost i) := by
      funext i
      rw [entryMean,set_eq (entrances_full full hx v),entryWeight_eq,← Ports.trim_mean]
      rfl
    rw [← eq]
    exact highest_spec full _ _ _

def outTrial (full : ∀ i, i ∈ vs) (hx : PathFeasible s t x) (p : Point V)
    (d : Metrics x) (K : ℚ) (G : V → ℚ) (v : V) (l : Exits hx v → ℚ) :
    LocalTrials hx (prices p {s,t}) d K G v l := by
  let w := bestTrial (exits_full full hx v) (internal_full full x v)
    (exitPorts hx v).trim.nonempty (fun a => a.val.1) (exitWeight hx v)
    (d v) l (fun i => half p {s,t} i.val) K (G v)
  have ok : w.Good (exitPorts hx v).trim (d v) l
      (fun i => halfPrice (prices p {s,t}) i.val) K (G v) := by
    unfold w
    rw [exitWeight_eq,half_eq]
    exact bestTrial_spec (exits_full full hx v) (internal_full full x v)
      (exitPorts hx v).trim (d v) l (fun i => halfPrice (prices p {s,t}) i.val) K (G v)
  exact ⟨w.b,w.y,w.label,w.stop,ok.1,ok.2.1,ok.2.2⟩

def inTrial (full : ∀ i, i ∈ vs) (hx : PathFeasible s t x) (p : Point V)
    (d : Metrics x) (K : ℚ) (F : V → ℚ) (v : V) (l : Entrances hx v → ℚ) :
    ForwardTrial hx (prices p {s,t}) d K F v l := by
  let w := bestTrial (entrances_full full hx v) (internal_full full x v)
    (entryPorts hx v).trim.nonempty (fun a => a.val.1) (entryWeight hx v)
    (reverseMetric (d v)) l (fun i => half p {s,t} i.val) K (F v)
  have ok : w.Good (entryPorts hx v).trim (reverseMetric (d v)) l
      (fun i => halfPrice (prices p {s,t}) i.val) K (F v) := by
    unfold w
    rw [entryWeight_eq,half_eq]
    exact bestTrial_spec (entrances_full full hx v) (internal_full full x v)
      (entryPorts hx v).trim (reverseMetric (d v)) l (fun i => halfPrice (prices p {s,t}) i.val) K (F v)
  exact ⟨w.b,w.y,w.label,w.stop,ok.1,ok.2.1,ok.2.2⟩

end ATSP.Runtime.Return
