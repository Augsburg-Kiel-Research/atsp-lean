/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP
set_option maxHeartbeats 1300000

@[expose] public section

/-! # Asymmetric tours and paths, Hexagon 2612.12539v1

We compare a tour to every point of the circulation relaxation at once.
The path and tour LPs have laminar support prices. The approximations here
include Theorems 1, 2 and 3, Propositions 1 and 5, and Appendix E.
The machine statements include polynomial bounds in the binary input length.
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

omit [Fintype V] [DecidableEq V] in
private theorem length_eq (c : DirectedMetric V) (u : V) (xs : List V) (v : V) :
    length c u xs v = Cslib.Algorithms.Lean.TSP.walkCost c.cost u xs v := by
  induction xs generalizing u with
  | nil => rfl
  | cons i xs ih => simp only [length, Cslib.Algorithms.Lean.TSP.walkCost, ih]

/-- Theorem 3. The same path is compared with all feasible path LP points. -/
theorem pathLP (c : DirectedMetric V) (s t : V) (hst : s ≠ t) :
    ∃ ys, Hamiltonian s t ys ∧ ∀ x : Amount V, PathFeasible s t x →
      length c s ys t ≤ 8995130 / 1000000 * price c.cost x := by
  obtain ⟨ys, ham, h⟩ := path_bound c hst
  exact ⟨ys,ham,fun x hx => (length_eq c s ys t).trans_le (h x hx)⟩

/-- Appendix I.7. A single path meets the two comparison guarantees. -/
theorem bothPaths (c : DirectedMetric V) (s t : V) (hst : s ≠ t)
    (ε : ℚ) (he : 0 < ε) :
    ∃ xs, Hamiltonian s t xs ∧
      (∀ ys, Spans s t ys → length c s xs t ≤ (5664071 / 1000000 + ε) * length c s ys t) ∧
      ∀ x : Amount V, PathFeasible s t x → length c s xs t ≤ 8995130 / 1000000 * price c.cost x := by
  obtain ⟨xs,⟨ham,h⟩,hb⟩ := joint_bound c hst he
  refine ⟨xs,ham,fun ys hy => ?_,fun x hx => (length_eq c s xs t).trans_le (hb x hx)⟩
  rw [length_eq,length_eq]
  exact h ys hy

/-- Theorem 1. One tour of the instance meets the refined bound against
every feasible solution of the circulation relaxation. -/
theorem finiteTour (c : DirectedMetric V) (r : V) (hn : 2 ≤ Fintype.card V) :
    ∃ xs, Hamiltonian r r xs ∧ ∀ x : Amount V, TourFeasible x →
      length c r xs r ≤ min (Nat.log 2 (Fintype.card V) : ℚ)
        (5664071 / 1000000 - (7755 / 1000) / Fintype.card V) * price c.cost x := by
  obtain ⟨xs, ham, h⟩ := finite_tour_bound c r hn
  exact ⟨xs,ham,fun x hx => (length_eq c r xs r).trans_le (h x hx)⟩

/-- Theorem 1 including singleton instances. -/
theorem tour (c : DirectedMetric V) (r : V) :
    ∃ xs, Hamiltonian r r xs ∧ ∀ x : Amount V, TourFeasible x →
      length c r xs r ≤ 5664071 / 1000000 * price c.cost x := by
  obtain ⟨xs, ham, h⟩ := tour_bound c r
  exact ⟨xs,ham,fun x hx => (length_eq c r xs r).trans_le (h x hx)⟩

/-- Theorem 2, the approximation guarantee. The comparison path may
repeat vertices. Its endpoints are prescribed. -/
theorem prescribedPath (c : DirectedMetric V) (s t : V) (hst : s ≠ t)
    (ε : ℚ) (he : 0 < ε) :
    ∃ xs, Hamiltonian s t xs ∧ ∀ ys, Spans s t ys →
      length c s xs t ≤ (5664071 / 1000000 + ε) * length c s ys t := by
  have h := prescribed_bound c hst he
  refine ⟨_,h.1,fun ys hy => ?_⟩
  rw [length_eq,length_eq]
  exact h.2 ys hy

/-- Proposition 5. The same path is compared with every feasible path LP vector. -/
theorem pathAtTwo (c : DirectedMetric V) (s t : V) (hst : s ≠ t) :
    ∃ ys, Hamiltonian s t ys ∧ ∀ x : Amount V, PathFeasible s t x →
      length c s ys t ≤ 37/4 * price c.cost x := by
  obtain ⟨ys, ham, h⟩ := Path.Rooted.scale_two_path c hst
  exact ⟨ys,ham,fun x hx => (length_eq c s ys t).trans_le
    (by rw [show (37:ℚ)/4 = 9.25 by decide +kernel]; exact h x hx)⟩

/-- Proposition 1. Both orientations are rounded and the less expensive tour wins. -/
theorem six (c : DirectedMetric V) (r : V) :
    ∃ xs, Hamiltonian r r xs ∧ ∀ x : Amount V, TourFeasible x →
      length c r xs r ≤ 6 * price c.cost x := by
  obtain ⟨xs, ham, h⟩ := Deletion.scale_two_tour c r
  exact ⟨xs,ham,fun x hx => (length_eq c r xs r).trans_le (h x hx)⟩

/-- A single tour meets the logarithmic LP bound on every finite directed
metric with a specified root. The singleton instance is included. -/
theorem logarithmic (c : DirectedMetric V) (r : V) :
    ∃ xs, Hamiltonian r r xs ∧ ∀ x : Amount V, TourFeasible x →
      length c r xs r ≤ (Nat.log 2 (Fintype.card V) : ℚ) * price c.cost x := by
  obtain ⟨xs, ham, h⟩ := Cover.logarithmic c r
  exact ⟨xs,ham,fun x hx => (length_eq c r xs r).trans_le (h x hx)⟩

/-- On 2 to 63 vertices this gives the full finite-size coefficient in Theorem 1. -/
theorem smallInstances (c : DirectedMetric V) (r : V) (hn : 2 ≤ Fintype.card V)
    (hs : Fintype.card V < 64) :
    ∃ xs, Hamiltonian r r xs ∧ ∀ x : Amount V, TourFeasible x →
      length c r xs r ≤ min (Nat.log 2 (Fintype.card V) : ℚ)
        (5664071 / 1000000 - (7755 / 1000) / Fintype.card V) * price c.cost x := by
  obtain ⟨xs, ham, h⟩ := Cover.through_63_tour c r hn hs
  exact ⟨xs,ham,fun x hx => (length_eq c r xs r).trans_le (h x hx)⟩

/-- Lemma 9 with the minimum-cost cover chosen before the circulation. -/
theorem looplessCover (c : DirectedMetric V) (U : Finset V) (h : 2 ≤ U.card) :
    ∃ σ : Equiv.Perm U, (∀ i, σ i ≠ i) ∧
      (∀ τ : Equiv.Perm U, (∀ i, τ i ≠ i) →
        ∑ i : U, c.cost i (σ i) ≤ ∑ i : U, c.cost i (τ i)) ∧
      ∀ x : Amount V, TourFeasible x → ∑ i : U, c.cost i (σ i) ≤ price c.cost x := by
  exact exists_min_cycleCover c U h

/-- A rational optimum and laminar support prices for (1). -/
theorem tourPrices (c : DirectedMetric V) (r : V) :
    ∃ x, TourFeasible x ∧ (∀ u, TourFeasible u → price c.cost x ≤ price c.cost u) ∧
      ∃ (Y : Shore {r} → ℚ) (π : V → ℚ), System 0 (arcCost c) x Y π ∧
        ∑ S, Y S = price c.cost x := by
  exact Prices.tour c r

/-- A rational optimum and laminar support prices for (2). -/
theorem pathPrices (c : DirectedMetric V) (s t : V) (hst : s ≠ t) :
    ∃ x, PathFeasible s t x ∧ (∀ u, PathFeasible s t u → price c.cost x ≤ price c.cost u) ∧
      ∃ (Y : Shore {s,t} → ℚ) (π : V → ℚ), System (terminals s t) (arcCost c) x Y π ∧
        (∑ S, Y S) + (π s - π t) = price c.cost x := by
  exact Prices.path c hst

/-- Lemma 1. Lower and upper flow in opposite directions share one split. -/
theorem rankSplit (rank : V → ℕ) (N : Finset V) (x : Amount V)
    (hx : TourFeasible x) (h : Rank.Supports rank N x) :
    ∃ φ : Amount V, Rank.Split rank N x φ ∧
      Rank.Split rank N (fun e => x (e.2,e.1)) (fun e => x (e.2,e.1) - φ (e.2,e.1)) := by
  obtain ⟨φ,hφ⟩ := Rank.exists_split hx h
  exact ⟨φ,hφ,hφ.reversed hx⟩

/-- Lemma 3. Preserve all divergences and all entries outside T × T.
A single choice works for every nonempty subset of T. -/
theorem subtreeSplit (x φ : Amount V) (T : Finset V) (hx : TourFeasible x)
    (hl : ∀ a, 0 ≤ φ a) (hu : ∀ a, φ a ≤ x a)
    (ht : T.Nonempty) (hp : T ≠ univ) (hb : ∀ i ∈ T, 0 ≤ div φ i) :
    ∃ y : Amount V, (∀ a, 0 ≤ y a ∧ y a ≤ x a) ∧
      (∀ a, ¬ (a.1 ∈ T ∧ a.2 ∈ T) → y a = φ a) ∧ (∀ i, div y i = div φ i) ∧
      ∀ D : Finset V, D.Nonempty → D ⊆ T → 1 - outgoing φ T ≤ incoming (x - y) D := by
  obtain ⟨y,h,f⟩ := Subtree.adjust hx hl hu ht hp hb
  exact ⟨y,fun a => ⟨h.lower a,h.upper a⟩,h.same,h.balance,fun D hn hs => f ⟨D,hn,hs⟩⟩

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
  obtain ⟨x,Y,π,s,l,hx,opt,h,eq,hl,len,save⟩ := Cover.Interval.priced_seed c r hn
  exact ⟨x,Y,π,s,l,hx,opt,h,eq,hl.1,hl.2,len,save⟩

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
  obtain ⟨q,ct,dt,cs,ds,S,i,M,h⟩ := Runtime.PlanTime.binary_tour.1
  refine ⟨q,ct,dt,cs,ds,S,i,M,?_⟩
  intro n c r hn
  let u : Runtime.DP.TourCase := ⟨n,r,c⟩
  obtain ⟨ham,cost⟩ := Runtime.PlanTime.binary_tour.2 u hn
  exact ⟨Runtime.finiteTour c r,ham,
    fun x hx => (length_eq c r _ r).trans_le (cost x hx), h u⟩

/-- Theorem 3 as a binary algorithm without a tolerance parameter. -/
theorem binarySharp :
    ∃ (q ct dt cs ds : ℕ) (S : Type) (_ : Finite S) (M : Turing.MultiTapeTM q Bool S),
      ∀ {n : ℕ} (c : DirectedMetric (Fin n)) (s t : Fin n), s ≠ t →
        ∃ l, Hamiltonian s t l ∧
          (∀ x, PathFeasible s t x → length c s l t ≤ 8995130 / 1000000 * price c.cost x) ∧
          M.ComputesInTimeAndSpace (inputBits c s t) (outputBits l)
            (ct * ((inputBits c s t).length + 1)^dt) (cs * ((inputBits c s t).length + 1)^ds) := by
  obtain ⟨q,ct,dt,cs,ds,S,i,M,h⟩ := Runtime.ReturnTime.binary_sharp
  refine ⟨q,ct,dt,cs,ds,S,i,M,?_⟩
  intro n c s t hst
  let u : Runtime.ReturnTime.Distinct := ⟨⟨n,(s,t),c⟩,hst⟩
  obtain ⟨ham,lp⟩ := Runtime.Return.solve_spec c hst
  refine ⟨Runtime.Return.solve c hst,ham,?_,h u⟩
  intro x hx
  rw [length_eq,show (8995130 / 1000000 : ℚ) = 8.995130 by norm_num]
  exact lp x hx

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
  obtain ⟨q,ct,dt,cs,ds,S,i,M,h⟩ :=
    (Runtime.ReturnTime.binary_path he).1
  refine ⟨q,ct,dt,cs,ds,S,i,M,?_⟩
  intro n c s t hst
  let u : Runtime.DP.PathCase := ⟨n,(s,t),c⟩
  let l := Runtime.ReturnTime.jointPath Runtime.PlanTime.tour ε u
  obtain ⟨⟨ham,cost⟩,lp,_⟩ :=
    (Runtime.ReturnTime.binary_path he).2 u hst
  refine ⟨l,ham,?_,?_,h u⟩
  · intro ys hy
    rw [length_eq,length_eq,show (5664071 / 1000000 : ℚ) = 5.664071 by norm_num]
    exact cost ys hy
  · intro x hx
    rw [length_eq,show (8995130 / 1000000 : ℚ) = 8.995130 by norm_num]
    exact lp x hx

end ATSP.Palomar
