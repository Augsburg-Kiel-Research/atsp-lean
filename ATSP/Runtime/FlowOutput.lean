/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlowRun
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.List.RowMajorFinRange
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reading the row-major flow returned by the solver -/

@[expose] public section
namespace ATSP.Runtime.Flow
open Finset ATSP.Network

variable {U E : Type*} [Fintype E] (C : Circuit U E)


open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow Cslib.WordRAM

def unpack (n : ℕ) (words : List ℕ) (u v : Fin n) :=
  words[u.val * n + v.val + 1]?.getD 0

def pack {I : CostFlowInstance} (a : Answer I) : List ℕ :=
  1 :: (((List.finRange I.n).flatMap fun u => (List.finRange I.n).map (a.1 u)) ++
    (List.finRange I.n).map (fun v => Signed.encode (a.2 v)))

theorem unpack_pack {I : CostFlowInstance} (a : Answer I) : unpack I.n (pack a) = a.1 := by
  funext u v
  let xs := (List.finRange I.n).flatMap fun u => (List.finRange I.n).map (a.1 u)
  have ht : u.val * I.n + v.val < xs.length := by
    rw [show xs.length = I.n * I.n from List.length_flatMap_finRange a.1]
    exact List.mul_add_lt_sq u.isLt v.isLt
  have he (ys : List ℕ) : u.val * I.n + v.val < (xs ++ ys).length := by
    rw [List.length_append]
    exact ht.trans_le (Nat.le_add_right _ _)
  rw [unpack,pack,List.getElem?_cons_succ,List.getElem?_eq_getElem (he _),
    List.getElem_append_left ht,Option.getD_some]
  exact List.getElem_flatMap_finRange a.1 u v ht

theorem pack_size {I : CostFlowInstance} (a : Answer I) :
    (pack a).length = I.n*I.n+I.n+1 := by
  rw [pack,List.length_cons,List.length_append,List.length_flatMap_finRange,List.length_map,
    List.length_finRange]

def words (solve : Procedure) (I : CostFlowInstance) :=
  match solve I with
  | none => []
  | some a => pack a

variable [DecidableEq U] {n : ℕ} (p : U ⊕ E ≃ Fin n)

def restore (w : List ℕ) := read C p (unpack n w)

variable [Fintype U] {solve : Procedure}

theorem restore_spec (h : Correct solve) :
    let w := words solve (instanceOf C p)
    w.length = n*n+n+1 ∧ restore C p w = run C p solve ∧ Optimal C (restore C p w) := by
  obtain ⟨a,hs,hr,ho⟩ := run_witness C p h
  have he : unpack n (pack a) = a.1 := unpack_pack a
  simp only [words,hs,restore,he]
  exact ⟨pack_size a,hr.symm,ho⟩

end ATSP.Runtime.Flow
