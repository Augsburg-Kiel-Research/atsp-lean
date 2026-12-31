/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.List.Nodup

/-! # Directed metrics and the two relaxations of Hexagon 2612.12539v1 -/

@[expose] public section
namespace ATSP
open Finset

variable {V : Type*}

/-- Zero costs between distinct vertices are allowed. -/
structure DirectedMetric (V : Type*) where
  cost : V → V → ℚ
  nonneg : ∀ i j, 0 ≤ cost i j
  diag : ∀ i, cost i i = 0
  triangle : ∀ i j k, cost i k ≤ cost i j + cost j k

/-- Only internal visits are stored. Equal endpoints denote an anchored tour. -/
def Spans (s t : V) (xs : List V) : Prop :=
  ∀ v, v ≠ s → v ≠ t → v ∈ xs

def Hamiltonian (s t : V) (xs : List V) : Prop :=
  Spans s t xs ∧ xs.Nodup ∧ s ∉ xs ∧ t ∉ xs

/-- On the original graph only, use zero entries for missing arcs and the diagonal. -/
abbrev Amount (V : Type*) := V × V → ℚ

variable [Fintype V]

def price (c : V → V → ℚ) (x : Amount V) : ℚ := ∑ i, ∑ j, c i j * x (i,j)

def div (x : Amount V) (i : V) : ℚ := (∑ j, x (i,j)) - ∑ j, x (j,i)

variable [DecidableEq V]

def outgoing (x : Amount V) (S : Finset V) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ univ \ S, x (i,j)

def incoming (x : Amount V) (S : Finset V) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ univ \ S, x (j,i)

/-- Equation (1). In particular there is no degree-one restriction. -/
structure TourFeasible (x : Amount V) : Prop where
  nonneg : ∀ e, 0 ≤ x e
  diag : ∀ v, x (v,v) = 0
  balance : ∀ v, div x v = 0
  cut : ∀ S : Finset V, S.Nonempty → S ≠ univ → 1 ≤ incoming x S

/-- Equation (2), including singleton internal shores. -/
structure PathFeasible (s t : V) (x : Amount V) : Prop where
  distinct : s ≠ t
  nonneg : ∀ e, 0 ≤ x e
  diag : ∀ v, x (v,v) = 0
  balance : ∀ v, div x v = (if v = s then 1 else 0) - (if v = t then 1 else 0)
  cut : ∀ S : Finset V, S.Nonempty → s ∉ S → t ∉ S → 1 ≤ incoming x S

end ATSP
