/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnSelect
public import ATSP.Runtime.PathPair
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Constructing the two return plans from a directed metric

This is the input side of the regional rounding problem. Both plans
share the optimal primal solution, price point, interval paths, chain,
metric and normalized table. Their portions and middle walks can differ.
-/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset ATSP.Path Prices Prices.Compact Cslib.Algorithms.Lean.TSP

variable {V : Type} [Fintype V] [DecidableEq V] {s t : V} {c : DirectedMetric V}

structure Plans (c : DirectedMetric V) (s t : V) where
  x : Amount V
  p : Point V
  paths : Fin 2 → List V
  feasible : PathFeasible s t x
  optimal : ∀ u, PathFeasible s t u → price c.cost x ≤ price c.cost u
  system : System (terminals s t) (arcCost c) x (prices p {s,t}) p.π
  pair : Pair x (prices p {s,t}) paths
  R : Finset V
  reps : Representatives x R
  order : Chain feasible R
  d : Metrics x
  hd : Internal (prices p {s,t}) d
  T : Path.Table x (prices p {s,t})
  P : ReturnPlan feasible R
  Q : ReturnPlan feasible R
  bound : ∀ u, PathFeasible s t u →
    min (scaledCharge order T d p.π P) (doubleCharge order (prices p {s,t}) d p.π Q) ≤
      8.995130 * price c.cost u

def assemble {vs : List V} (full : ∀ i, i ∈ vs)
    {x : Amount V} {p : Point V} {L : Fin 2 → List V}
    (hx : PathFeasible s t x)
    (opt : ∀ y, PathFeasible s t y → price c.cost x ≤ price c.cost y)
    (H : System (terminals s t) (arcCost c) x (prices p {s,t}) p.π)
    (pair : Pair x (prices p {s,t}) L) : Plans c s t :=
  let hr := roots_spec full x
  let C := chain full hr hx
  let d := metrics full x H.nonneg
  let hd := metrics_spec full x H.nonneg
  let T := table full H
  ⟨x,p,L,hx,opt,H,pair,roots full x,hr,C,d,hd,T,scaled C d T full,
    joined T hx (roots full x) pair,fun u hu => (selection C d T full hr H hd pair).trans
      (mul_le_mul_of_nonneg_left (opt u hu) (by norm_num))⟩

variable [o : BoxLP.Order V]

def run (c : DirectedMetric V) (hst : s ≠ t) : Plans c s t := by
  match he : PathPack.run c s t with
  | none =>
    exact False.elim (by
      obtain ⟨_,_,_,h,_⟩ := PathPack.run_spec c hst
      rw [he] at h
      cases h)
  | some ((x,p),L) =>
    have ok : PathFeasible s t x ∧
        (∀ y, PathFeasible s t y → price c.cost x ≤ price c.cost y) ∧
        System (terminals s t) (arcCost c) x (prices p {s,t}) p.π ∧
        Pair x (prices p {s,t}) L := by
      obtain ⟨x',p',L',hh,hx,ho,H,_,_,hp,_⟩ := PathPack.run_spec c hst
      obtain ⟨hxp,rfl⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans hh))
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxp
      exact ⟨hx,ho,H,hp⟩
    exact assemble o.full ok.1 ok.2.1 ok.2.2.1 ok.2.2.2

omit o in
theorem Plans.compare (a : Plans c s t) {u v : List V}
    (hu : Hamiltonian s t u) (hv : Hamiltonian s t v)
    (scaledCost : walkCost c.cost s u t ≤ scaledCharge a.order a.T a.d a.p.π a.P)
    (doubleCost : walkCost c.cost s v t ≤
      doubleCharge a.order (prices a.p {s,t}) a.d a.p.π a.Q) :
    let l := if walkCost c.cost s u t ≤ walkCost c.cost s v t then u else v
    Hamiltonian s t l ∧
      ∀ y, PathFeasible s t y → walkCost c.cost s l t ≤ 8.995130 * price c.cost y := by
  dsimp only
  split
  · next le => exact ⟨hu,fun y hy => (le_min scaledCost (le.trans doubleCost)).trans (a.bound y hy)⟩
  · next h => exact ⟨hv,fun y hy =>
      (le_min ((le_of_not_ge h).trans scaledCost) doubleCost).trans (a.bound y hy)⟩

end ATSP.Runtime.Return
