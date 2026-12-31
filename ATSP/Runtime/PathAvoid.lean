/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Initial
public import ATSP.Path.Avoid
public import ATSP.Path.SameSide

/-! # Avoidability for the computed path prices

Recover the secondary optimum attached to the actual initial LP answer.
Its decoded price system is stable, so each positively priced shore can
be avoided by a support path between the prescribed endpoints.
-/

set_option synthInstance.maxSize 4096
@[expose] public section
namespace ATSP.Runtime.PathPack
open Prices ATSP.Prices.Compact

variable {V : Type} [Fintype V] [DecidableEq V] [BoxLP.Order V]
    {s t : V} {c : DirectedMetric V} {a : Initial.Output V} {E : BoxLP.Enumeration}

theorem avoiding (hst : s ≠ t)
    (he : Initial.run E {s,t} (terminals s t) c = some a) :
    (∑ S, prices a.2 {s,t} S) - (a.2.π t - a.2.π s) = price c.cost a.1 ∧
      ∀ S, 0 < prices a.2 {s,t} S → ATSP.Path.Avoids a.1 S.val s t := by
  obtain ⟨z,hz,opt,_⟩ := Bound.Capped.solve_path (g := c) (BoxLP.correct E)
    (fun i j => Optimize.width_bits (arcCost c) (i,j)) hst
  have primal : Initial.primal E {s,t} (terminals s t) c = some z := hz
  obtain ⟨w,hw,best,sys,_⟩ := Optimize.tariff_prices (B := {s,t}) (b := terminals s t)
    (BoxLP.correct E) (Optimize.width_bits (terminals s t))
    (fun i j => Optimize.width_bits (arcCost c) (i,j))
    (Optimize.width_bits (ATSP.Runtime.Compact.project z)) opt
  have solved : Initial.run E {s,t} (terminals s t) c =
      some (ATSP.Runtime.Compact.project z,TariffLP.unpack w) := by
    simp [Initial.run,primal,Optimize.pricePoint,hw]
  rw [Option.some.inj (he.symm.trans solved)]
  exact ⟨ATSP.Path.path_value sys,fun S hS => ATSP.Path.avoids best.best.stable (S := S) hS⟩

end ATSP.Runtime.PathPack
