/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Perm
public import Cslib.Computability.Encoding.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic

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

namespace ATSP.Prices
open Finset
variable {V : Type*} [DecidableEq V]
abbrev Shore (B : Finset V) := {S : Finset V // S.Nonempty ∧ Disjoint S B}

def enters (S : Finset V) (e : V × V) : ℚ :=
  if e.2 ∈ S ∧ e.1 ∉ S then 1 else 0
variable [Fintype V] {B : Finset V}
def charge (Y : Shore B → ℚ) (π : V → ℚ) (e : V × V) : ℚ :=
  (∑ S, Y S * enters S.val e) + (π e.1 - π e.2)

def value (b : V → ℚ) (Y : Shore B → ℚ) (π : V → ℚ) : ℚ :=
  (∑ S, Y S) + ∑ v, b v * π v

def Strong (x : Amount V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S,
    Relation.ReflTransGen (fun i j => i ∈ S ∧ j ∈ S ∧ 0 < x (i,j)) u v

/-- Support equations with an exact objective. All positively priced shores
are tight, laminar and strongly connected. -/
structure System (b : V → ℚ) (c x : Amount V) (Y : Shore B → ℚ) (π : V → ℚ) : Prop where
  nonneg : ∀ S, 0 ≤ Y S
  tight : ∀ S, 0 < Y S → incoming x S.val = 1
  laminar : ∀ S T, 0 < Y S → 0 < Y T → Disjoint S.val T.val ∨ S.val ⊆ T.val ∨ T.val ⊆ S.val
  strong : ∀ S, 0 < Y S → Strong x S.val
  cost : ∀ e, 0 < x e → charge Y π e = c e
  total : value b Y π = c ⬝ᵥ x

def arcCost (c : DirectedMetric V) : Amount V := fun e => c.cost e.1 e.2

def terminals (s t : V) (i : V) : ℚ := (if i = s then 1 else 0) - (if i = t then 1 else 0)

end ATSP.Prices

namespace ATSP.Rank
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- At each undesignated real vertex, its last shore contains its whole
rank, contains no lower vertex, and is either the whole quotient or a
tight shore with a vertex outside the undesignated set. -/
def Supports (rank : V → ℕ) (N : Finset V) (x : Amount V) : Prop :=
  ∀ i ∈ N, ∃ L : Finset V,
    (∀ j, rank j = rank i → j ∈ L) ∧ (∀ j ∈ L, rank i ≤ rank j) ∧
    (L = univ ∨ incoming x L = 1 ∧ ∃ j ∈ L, j ∉ N)

/-- The lower part of the split. Its complement `x - φ` is the upper part. -/
structure Split (rank : V → ℕ) (N : Finset V) (x φ : Amount V) : Prop where
  nonneg : ∀ e, 0 ≤ φ e
  le : ∀ e, φ e ≤ x e
  increasing : ∀ i j, rank i < rank j → φ (i,j) = x (i,j)
  decreasing : ∀ i j, rank j < rank i → φ (i,j) = 0
  divergence : ∀ i ∈ N, 0 ≤ div φ i

end ATSP.Rank

namespace ATSP.Network
variable {V : Type*}

/-- Last vertex of a walk specified by its start and all successive destinations. -/
def finish : V → List V → V
  | s, [] => s
  | _, v :: vs => finish v vs

/-- Sum of the arc charges, including any loops actually traversed. -/
def charge (c : V → V → ℚ) : V → List V → ℚ
  | _, [] => 0
  | s, v :: vs => c s v + charge c v vs

end ATSP.Network

/-! # Asymmetric tours and paths, Hexagon 2612.12539v1

We compare a tour to every point of the circulation relaxation at once.
The path and tour LPs have laminar support prices. The approximations here
include Theorems 1, 2 and 3, Propositions 1 and 5, and Appendix E.
These statements concern the approximation guarantees.
-/

namespace ATSP.Palomar
open Finset Prices
variable {V : Type*}

/-- Total length with fixed first and last vertex. -/
def length (c : DirectedMetric V) (u : V) (xs : List V) (v : V) : ℚ :=
  match xs with
  | [] => c.cost u v
  | i :: is => c.cost u i + length c i is v

variable [Fintype V] [DecidableEq V]

/-- Theorem 3. The same path is compared with all feasible path LP points. -/
theorem pathLP (c : DirectedMetric V) (s t : V) (hst : s ≠ t) :
    ∃ ys, Hamiltonian s t ys ∧ ∀ x : Amount V, PathFeasible s t x →
      length c s ys t ≤ 8995130 / 1000000 * price c.cost x := by
  sorry

/-- Appendix I.7. A single path meets the two comparison guarantees. -/
theorem bothPaths (c : DirectedMetric V) (s t : V) (hst : s ≠ t)
    (ε : ℚ) (he : 0 < ε) :
    ∃ xs, Hamiltonian s t xs ∧
      (∀ ys, Spans s t ys → length c s xs t ≤ (5664071 / 1000000 + ε) * length c s ys t) ∧
      ∀ x : Amount V, PathFeasible s t x → length c s xs t ≤ 8995130 / 1000000 * price c.cost x := by
  sorry

/-- Theorem 1. One tour of the instance meets the refined bound against
every feasible solution of the circulation relaxation. -/
theorem finiteTour (c : DirectedMetric V) (r : V) (hn : 2 ≤ Fintype.card V) :
    ∃ xs, Hamiltonian r r xs ∧ ∀ x : Amount V, TourFeasible x →
      length c r xs r ≤ min (Nat.log 2 (Fintype.card V) : ℚ)
        (5664071 / 1000000 - (7755 / 1000) / Fintype.card V) * price c.cost x := by
  sorry

/-- Theorem 1 including singleton instances. -/
theorem tour (c : DirectedMetric V) (r : V) :
    ∃ xs, Hamiltonian r r xs ∧ ∀ x : Amount V, TourFeasible x →
      length c r xs r ≤ 5664071 / 1000000 * price c.cost x := by
  sorry

/-- Theorem 2, the approximation guarantee. The comparison path may
repeat vertices. Its endpoints are prescribed. -/
theorem prescribedPath (c : DirectedMetric V) (s t : V) (hst : s ≠ t)
    (ε : ℚ) (he : 0 < ε) :
    ∃ xs, Hamiltonian s t xs ∧ ∀ ys, Spans s t ys →
      length c s xs t ≤ (5664071 / 1000000 + ε) * length c s ys t := by
  sorry

/-- Proposition 5. The same path is compared with every feasible path LP vector. -/
theorem pathAtTwo (c : DirectedMetric V) (s t : V) (hst : s ≠ t) :
    ∃ ys, Hamiltonian s t ys ∧ ∀ x : Amount V, PathFeasible s t x →
      length c s ys t ≤ 37/4 * price c.cost x := by
  sorry

/-- Proposition 1. Both orientations are rounded and the less expensive tour wins. -/
theorem six (c : DirectedMetric V) (r : V) :
    ∃ xs, Hamiltonian r r xs ∧ ∀ x : Amount V, TourFeasible x →
      length c r xs r ≤ 6 * price c.cost x := by
  sorry

/-- A single tour meets the logarithmic LP bound on every finite directed
metric with a specified root. The singleton instance is included. -/
theorem logarithmic (c : DirectedMetric V) (r : V) :
    ∃ xs, Hamiltonian r r xs ∧ ∀ x : Amount V, TourFeasible x →
      length c r xs r ≤ (Nat.log 2 (Fintype.card V) : ℚ) * price c.cost x := by
  sorry

/-- On 2 to 63 vertices this gives the full finite-size coefficient in Theorem 1. -/
theorem smallInstances (c : DirectedMetric V) (r : V) (hn : 2 ≤ Fintype.card V)
    (hs : Fintype.card V < 64) :
    ∃ xs, Hamiltonian r r xs ∧ ∀ x : Amount V, TourFeasible x →
      length c r xs r ≤ min (Nat.log 2 (Fintype.card V) : ℚ)
        (5664071 / 1000000 - (7755 / 1000) / Fintype.card V) * price c.cost x := by
  sorry

/-- Lemma 9 with the minimum-cost cover chosen before the circulation. -/
theorem looplessCover (c : DirectedMetric V) (U : Finset V) (h : 2 ≤ U.card) :
    ∃ σ : Equiv.Perm U, (∀ i, σ i ≠ i) ∧
      (∀ τ : Equiv.Perm U, (∀ i, τ i ≠ i) →
        ∑ i : U, c.cost i (σ i) ≤ ∑ i : U, c.cost i (τ i)) ∧
      ∀ x : Amount V, TourFeasible x → ∑ i : U, c.cost i (σ i) ≤ price c.cost x := by
  sorry

/-- A rational optimum and laminar support prices for (1). -/
theorem tourPrices (c : DirectedMetric V) (r : V) :
    ∃ x, TourFeasible x ∧ (∀ u, TourFeasible u → price c.cost x ≤ price c.cost u) ∧
      ∃ (Y : Shore {r} → ℚ) (π : V → ℚ), System 0 (arcCost c) x Y π ∧
        ∑ S, Y S = price c.cost x := by
  sorry

/-- A rational optimum and laminar support prices for (2). -/
theorem pathPrices (c : DirectedMetric V) (s t : V) (hst : s ≠ t) :
    ∃ x, PathFeasible s t x ∧ (∀ u, PathFeasible s t u → price c.cost x ≤ price c.cost u) ∧
      ∃ (Y : Shore {s,t} → ℚ) (π : V → ℚ), System (terminals s t) (arcCost c) x Y π ∧
        (∑ S, Y S) + (π s - π t) = price c.cost x := by
  sorry

/-- Lemma 1. Lower and upper flow in opposite directions share one split. -/
theorem rankSplit (rank : V → ℕ) (N : Finset V) (x : Amount V)
    (hx : TourFeasible x) (h : Rank.Supports rank N x) :
    ∃ φ : Amount V, Rank.Split rank N x φ ∧
      Rank.Split rank N (fun e => x (e.2,e.1)) (fun e => x (e.2,e.1) - φ (e.2,e.1)) := by
  sorry

/-- Lemma 3. Preserve all divergences and all entries outside T × T.
A single choice works for every nonempty subset of T. -/
theorem subtreeSplit (x φ : Amount V) (T : Finset V) (hx : TourFeasible x)
    (hl : ∀ a, 0 ≤ φ a) (hu : ∀ a, φ a ≤ x a)
    (ht : T.Nonempty) (hp : T ≠ univ) (hb : ∀ i ∈ T, 0 ≤ div φ i) :
    ∃ y : Amount V, (∀ a, 0 ≤ y a ∧ y a ≤ x a) ∧
      (∀ a, ¬ (a.1 ∈ T ∧ a.2 ∈ T) → y a = φ a) ∧ (∀ i, div y i = div φ i) ∧
      ∀ D : Finset V, D.Nonempty → D ⊆ T → 1 - outgoing φ T ≤ incoming (x - y) D := by
  sorry

/-- The enlarged seed in Appendix E, equation (23). The list includes
the return to its initial vertex. -/
theorem pricedSeed (c : DirectedMetric V) (r : V) (hn : 14 ≤ Fintype.card V) :
    ∃ (x : Amount V) (Y : Shore {r} → ℚ) (π : V → ℚ) (s : V) (l : List V),
      TourFeasible x ∧ (∀ u, TourFeasible u → price c.cost x ≤ price c.cost u) ∧
      System 0 (arcCost c) x Y π ∧ ∑ R, Y R = price c.cost x ∧
      (s :: l).IsChain (fun i j => 0 < x (i,j)) ∧ Network.finish s l = s ∧
      l.length ≤ 3 * Fintype.card V ∧
      (7755 / 1000) / Fintype.card V * price c.cost x ≤
        3585 / 1000 * (∑ R, if Disjoint R.val (s :: l).toFinset then 0 else Y R)
          - Network.charge c.cost s l := by
  sorry

open Cslib.Encoding

/-- A signed numerator in binary followed by the positive denominator. -/
def rationalBits (a : ℚ) : List Bool :=
  delimit (decide (a.num < 0) :: a.num.natAbs.bits) ++ a.den.bits

/-- The order, the two endpoints and the cost matrix in row-major order.
The endpoints coincide for an anchored tour. -/
def inputBits {n : ℕ} (c : DirectedMetric (Fin n)) (s t : Fin n) : List Bool :=
  delimit n.bits ++ (delimit (delimit s.val.bits ++ t.val.bits) ++
    ((List.finRange n).flatMap fun i => (List.finRange n).map (c.cost i)).flatMap
      (delimit ∘ rationalBits))

/-- The output lists the internal vertices in traversal order. -/
def outputBits {n : ℕ} (l : List (Fin n)) : List Bool :=
  encList encNat (l.map Fin.val)

/-- Theorem 1 with a single binary multitape machine for all orders at least two. -/
theorem binaryTour :
    ∃ (q ct dt cs ds : ℕ) (S : Type) (_ : Finite S) (M : Turing.MultiTapeTM q Bool S),
      ∀ {n : ℕ} (c : DirectedMetric (Fin n)) (r : Fin n), 2 ≤ n →
        ∃ l, Hamiltonian r r l ∧
          (∀ x, TourFeasible x → length c r l r ≤
            min (Nat.log 2 n : ℚ) (5664071 / 1000000 - (7755 / 1000) / n) * price c.cost x) ∧
          M.ComputesInTimeAndSpace (inputBits c r r) (outputBits l)
            (ct * ((inputBits c r r).length + 1)^dt) (cs * ((inputBits c r r).length + 1)^ds) := by
  sorry

/-- Theorem 3 as a binary algorithm without a tolerance parameter. -/
theorem binarySharp :
    ∃ (q ct dt cs ds : ℕ) (S : Type) (_ : Finite S) (M : Turing.MultiTapeTM q Bool S),
      ∀ {n : ℕ} (c : DirectedMetric (Fin n)) (s t : Fin n), s ≠ t →
        ∃ l, Hamiltonian s t l ∧
          (∀ x, PathFeasible s t x → length c s l t ≤ 8995130 / 1000000 * price c.cost x) ∧
          M.ComputesInTimeAndSpace (inputBits c s t) (outputBits l)
            (ct * ((inputBits c s t).length + 1)^dt) (cs * ((inputBits c s t).length + 1)^ds) := by
  sorry

/-- Theorems 2 and 3 with one output. The machine and the polynomial
bounds may depend on the fixed tolerance. -/
theorem binaryPath (ε : ℚ) (he : 0 < ε) :
    ∃ (q ct dt cs ds : ℕ) (S : Type) (_ : Finite S) (M : Turing.MultiTapeTM q Bool S),
      ∀ {n : ℕ} (c : DirectedMetric (Fin n)) (s t : Fin n), s ≠ t →
        ∃ l, Hamiltonian s t l ∧
          (∀ ys, Spans s t ys → length c s l t ≤ (5664071 / 1000000 + ε) * length c s ys t) ∧
          (∀ x, PathFeasible s t x → length c s l t ≤ 8995130 / 1000000 * price c.cost x) ∧
          M.ComputesInTimeAndSpace (inputBits c s t) (outputBits l)
            (ct * ((inputBits c s t).length + 1)^dt) (cs * ((inputBits c s t).length + 1)^ds) := by
  sorry

end ATSP.Palomar
