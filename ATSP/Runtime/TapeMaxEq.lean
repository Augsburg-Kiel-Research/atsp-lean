/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.TapeMax

/-! # The optimizer returns precisely the ordered primal variables -/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
@[expose] public section
namespace ATSP.Runtime.Tape
open BoxLP Matrix

variable {I J : Type} (r : Order I) (s : Order J)
    (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ) (k : ℕ)

def problem : Program :=
  ((k,s.items.map c),(r.items.map fun i => s.items.map (A i),r.items.map b))

theorem dualRows_eq (neg : Bool) :
    dualRows (problem r s A b c k) neg = s.items.map fun j =>
      (s.items.map fun _ => (0 : ℚ)) ++
      (r.items.map fun i => if neg then -A i j else A i j) := by
  apply List.ext_getElem (by simp [dualRows,problem])
  intro j _ hj
  have hj' : j < s.items.length := by simpa using hj
  have hi (i : I) : j < (s.items.map (A i)).length := by simpa using hj'
  simp only [dualRows,problem,zeroes,List.getElem_map,List.getElem_range,
    List.map_map,Function.comp_def,List.getD_eq_getElem _ _ (hi _)]

variable [DecidableEq I]

theorem nonpositive_eq (l : List I) (nd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    nonpositive l.length i = l.map (Pi.single l[i] (-1)) := by
  apply List.ext_getElem (by simp [nonpositive])
  intro j _ hj
  have hj' : j < l.length := by simpa using hj
  have eq : l[j] = l[i] ↔ j = i := nd.getElem_inj_iff
  simp only [nonpositive,List.getElem_map,List.getElem_range,Pi.single_apply,eq]

@[instance_reducible] def maxR := r.sum (r.sum (s.sum (s.sum unitOrder)))

theorem optimalQuery_eq :
    optimalQuery (problem r s A b c k) =
      query (maxR r s) (s.sum r) (Optimality.matrix A b c) (Optimality.rhs b c) k := by
  simp only [optimalQuery,optimalRows,dualRows_eq,optimalRhs]
  simp only [query,problem,maxR,Order.sum,unitOrder,List.length_append,List.length_map,
    List.map_append,List.map_map,Function.comp_def,List.map_cons,List.map_nil,
    Optimality.matrix,Optimality.rhs,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,
    Pi.zero_apply,Pi.neg_apply,zeroes,Bool.false_eq_true,ite_true,ite_false,Prod.mk.injEq]
  refine ⟨trivial,?_,trivial⟩
  apply congrArg₂ (· ++ ·) rfl
  apply congrArg₂ (· ++ ·) _ rfl
  apply List.ext_getElem (by simp)
  intro i _ hi
  have hi' : i < r.items.length := by simpa using hi
  simp only [List.getElem_map,List.getElem_range,nonpositive_eq _ r.nodup hi']

variable [DecidableEq J] [Fintype I] [Fintype J]

theorem maximize_eq :
    letI := r
    letI := s
    maximize (problem r s A b c k) =
      response s (Optimize.maximum (solver standard) A b c k) := by
  rw [maximize,optimalQuery_eq,solve_eq]
  change _ = response s ((run (maxR r s) (s.sum r)
    (Optimality.matrix A b c) (Optimality.rhs b c) k).map Optimality.primal)
  cases run (maxR r s) (s.sum r) (Optimality.matrix A b c) (Optimality.rhs b c) k with
  | none => simp [keepPrimal,response]
  | some z =>
    simp [problem,response,keepPrimal,Order.sum,Optimality.primal,List.map_map]

end ATSP.Runtime.Tape
