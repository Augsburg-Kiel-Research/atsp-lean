/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlowSolver
public import ATSP.Machine.RuntimeMenu
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-! # Presenting dense cost-flow matrices to the binary solver

Only dimensions and subscripts use unary counters. Capacities, signed
costs, balances, and all returned words use binary throughout. -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.FlowTape
open ATSP.Machine Turing.MultiTapeTM ComputableInPolyTime Cslib.WordRAM
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

def grid (n : ℕ) (f : ℕ → ℕ → ℚ) : List ℚ :=
  (List.range n).flatMap fun i => (List.range n).map (f i)

def dense (n : ℕ) (a c : ℕ → ℕ → ℚ) (b : ℕ → ℚ) : CostFlowInstance where
  n := n
  cap i j := (a i.val j.val).num.natAbs
  cost i j := (c i.val j.val).num
  balance i := (b i.val).num

theorem signed_time : ComputableInPolyTime Signed.encode encIntBin encNat := by
  have b := intBin_isNeg.cond' (const (encOut := encNat) 1) (const 0)
  have a := binary_add' intBin_natAbs intBin_natAbs
  apply (binary_add' a b).of_enc_eq
  intro z
  by_cases h : z < 0 <;> simp [Signed.encode,two_mul,h]

theorem signed_list_time : ComputableInPolyTime
    (List.map (fun q : ℚ => Signed.encode q.num)) (encList encRat) (encList encNat) :=
  map (signed_time.comp rat_num)

theorem index_map {A : Type} (n : ℕ) (f : ℕ → A) :
    (List.finRange n).map (fun i => f i.val) = (List.range n).map f := by
  apply List.ext_getElem <;> simp

theorem flatten_map {A : Type} (n : ℕ) (f : ℕ → ℕ → ℚ) (g : ℚ → A) :
    (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => g (f i.val j.val))) =
      (grid n f).map g := by
  have eq : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  simp only [grid,eq,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]

theorem words (n : ℕ) (a c : ℕ → ℕ → ℚ) (b : ℕ → ℚ) :
    (dense n a c b).encode = n ::
      ((grid n a).map (fun q => q.num.natAbs) ++
       (grid n c).map (fun q => Signed.encode q.num) ++
       ((List.range n).map b).map (fun q => Signed.encode q.num)) := by
  simp only [CostFlowInstance.encode,dense,List.map_map]
  rw [flatten_map n a (fun q => q.num.natAbs),flatten_map n c (fun q => Signed.encode q.num),
    index_map n (fun i => Signed.encode (b i).num)]
  rfl

theorem dense_time {R : Type} [Code R] {n : R → ℕ} {a c : R → ℕ → ℕ → ℚ}
    {b : R → ℕ → ℚ} (hn : Runs id n)
    (ha : Runs id (fun x => grid (n x) (a x)))
    (hc : Runs id (fun x => grid (n x) (c x)))
    (hb : Runs id (fun x => (List.range (n x)).map (b x))) :
    ComputableInPolyTime (fun x => dense (n x) (a x) (c x) (b x)) code encCostFlowInstance := by
  have ca := (map (intBin_natAbs.comp rat_num)).comp ha.realize
  have co := signed_list_time.comp hc.realize
  have ba := signed_list_time.comp hb.realize
  have ac := (listAppend encNat).comp (ca.prod co)
  apply ((cons encNat).comp ((unary_to_binary.comp hn.realize).prod
    ((listAppend encNat).comp (ac.prod ba)))).of_enc_eq
  intro x
  simp only [encCostFlowInstance_apply,words,Function.comp_def]

end ATSP.Runtime.FlowTape
