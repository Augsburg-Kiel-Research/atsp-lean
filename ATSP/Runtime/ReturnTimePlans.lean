/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeSavings
public import ATSP.Runtime.ReturnTimeJoin
public import ATSP.Runtime.ReturnTimePair

/-! # The two return plans from the numbered metric alone

The index type records the success of the compact LP. Its actual input
is exactly the metric and endpoints. All plan queries have uniform
machines taking just that input and the query key.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Prices Prices.Compact Finset

abbrev Instance := {z : Case // z.s ≠ z.t}

namespace Instance

abbrev data (u : Instance) := Case.data u.val
abbrev flow (u : Instance) := u.val.a.1
abbrev point (u : Instance) := u.val.a.2
abbrev source (u : Instance) := u.val.s
abbrev sink (u : Instance) := u.val.t
abbrev vertices (u : Instance) := List.finRange u.val.n
abbrev roots (u : Instance) := Return.roots (finOrder u.val.n).full (flow u)

theorem solved (u : Instance) :
    Initial.Valid {source u,sink u} (terminals (source u) (sink u)) u.val.c u.val.a ∧
    PathFeasible (source u) (sink u) (flow u) ∧
      ∀ y, PathFeasible (source u) (sink u) y →
        price u.val.c.cost (flow u) ≤ price u.val.c.cost y := by
  obtain ⟨a,h,ok⟩ := Initial.path standard u.val.c u.property
  obtain rfl := Option.some.inj (h.symm.trans u.val.result)
  exact ok

theorem feasible (u : Instance) : PathFeasible (source u) (sink u) (flow u) := (solved u).2.1

theorem system (u : Instance) :
    System (terminals (source u) (sink u)) (arcCost u.val.c) (flow u)
      (prices (point u) {source u,sink u}) (point u).π := (solved u).1.sys

theorem representatives (u : Instance) : Representatives (flow u) (roots u) :=
  Return.roots_spec (finOrder u.val.n).full _

abbrev paths (u : Instance) := PathPack.paths (finOrder u.val.n) (flow u) (source u) (sink u) (point u)

theorem paired (u : Instance) :
    Pair (flow u) (prices (point u) {source u,sink u}) (paths u) :=
  PathPack.paths_spec _ (feasible u) (system u) (PathPack.avoiding u.property u.val.result).2

def plans (u : Instance) : Return.Plans u.val.c (source u) (sink u) :=
  Return.assemble (finOrder u.val.n).full (feasible u) (solved u).2.2 (system u) (paired u)

theorem run_eq (u : Instance) : Return.run u.val.c u.property = plans u := by
  have he : PathPack.run u.val.c u.val.s u.val.t = some ((flow u,point u),paths u) := by
    simp [PathPack.run,u.val.result]
    rfl
  unfold Return.run
  split
  · next h => rw [he] at h; cases h
  · next x p L h =>
    obtain ⟨hxp,rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans he))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxp
    rfl

theorem core : Core data flow point source sink := by
  have v := Runs.input data
  have h := tables_time.reindex (fun u : Instance => u.val)
  exact ⟨v.fst.fst.pair h.fst,HasHeights.of_columns v.fst.fst h.snd,
    v.fst.snd.fst,v.fst.snd.snd⟩

theorem components : HasVertices data roots := roots_time core.graph

theorem scaled : Ready data (fun u => (plans u).P) :=
  core.scaled representatives components feasible system

theorem joined : Ready data (fun u => (plans u).Q) :=
  core.joined feasible system paired roots
    (paths_time core.graph core.heights core.start core.stop)

end Instance
end ATSP.Runtime.ReturnTime
