/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.SplitLP
public import ATSP.Runtime.BoxRunner
public import ATSP.Runtime.ReachTime

/-! # The split LP at a newly visited region

The input consists of the primal arc table and two vertex lists. The
first two groups of rows bound each individual arc. The last group
enforces the divergence inequalities at unvisited vertices of the region.
-/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000
@[expose] public section
namespace ATSP.Runtime.SplitLP
open ATSP.Machine Rank Deletion BoxLP
open Pricing (vertex val val_vector ind unitAt)
open Flat (Key pairs arcs)

variable {n : ℕ}

def tag : Row (Fin n) → Key
  | .inl (i,j) => (0,0,i.val,j.val)
  | .inr (.inl (i,j)) => (1,0,i.val,j.val)
  | .inr (.inr i) => (2,0,0,i.val)

def keys (n : ℕ) :=
  pairs 0 n ++ (pairs 1 n ++ (List.range n).map fun i => (2,0,0,i))

@[instance_reducible] def rowOrder (n : ℕ) := (inferInstance : Order (Row (Fin n)))
@[instance_reducible] def arcOrder (n : ℕ) := (inferInstance : Order (Fin n × Fin n))

theorem keys_eq (n : ℕ) : keys n = (rowOrder n).items.map tag := by
  have he : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  have ho : (rowOrder n).items =
      ((List.finRange n).product (List.finRange n)).map Sum.inl ++
      ((((List.finRange n).product (List.finRange n)).map Sum.inl ++
        (List.finRange n).map Sum.inr).map Sum.inr) := rfl
  simp only [keys,pairs,he,ho,List.product,List.map_append,List.map_flatMap,List.map_map,
    List.flatMap_map,Function.comp_def,tag]

def coefficient (U : List ℕ) (i j : Key) :=
  let v := i.2.2.2
  let c := unitAt j 0 0 i.2.2.1 v
  if i.1 = 0 then c else if i.1 = 1 then -c else
    if v ∈ U then -(ind v j.2.2.1 - ind v j.2.2.2) else 0

def rankOf (W : List ℕ) (i : ℕ) : ℕ := if i ∈ W then 1 else 0

def limit (n : ℕ) (x : List ℚ) (W : List ℕ) (i : Key) : ℚ :=
  let a := i.2.2.1
  let b := i.2.2.2
  let v := val n x a b
  if i.1 = 0 then (if rankOf W b < rankOf W a then 0 else v)
  else if i.1 = 1 then -(if rankOf W a < rankOf W b then v else 0)
  else 0

variable (x : Amount (Fin n)) (W N : Finset (Fin n))

theorem rankOf_eq (i : Fin n) : rankOf (pack (vertex n) W) i.val = level W i := by
  change rankOf (pack (vertex n) W) (vertex n i) = _
  simp [rankOf,level]

theorem limit_eq (i : Row (Fin n)) :
    limit n (Flat.vector x) (pack (vertex n) W) (tag i) = rhs (level W) x i := by
  rcases i with ⟨i,j⟩|⟨i,j⟩|i <;> simp [limit,rhs,tag,up,rankOf_eq,val_vector]

theorem coefficient_eq (i : Row (Fin n)) (j : Fin n × Fin n) :
    coefficient (pack (vertex n) N) (tag i) (Flat.col (Compact.arc j)) = matrix N i j := by
  rcases j with ⟨a,b⟩
  have hm (v : Fin n) : v.val ∈ pack (vertex n) N ↔ v ∈ N := packed_mem (vertex n) _ v
  rcases i with ⟨i,j⟩|⟨i,j⟩|i <;>
    simp [coefficient,matrix,tag,Flat.col,Compact.arc,unitAt,ind,Pi.single_apply,hm,
      Prices.incidence,Fin.ext_iff,neg_ite,eq_comm]

def request (n : ℕ) (a : List ℚ) (w u : List ℕ) : Tape.Query :=
  (((arcs n).length,Flat.width a),((keys n).map fun i => (arcs n).map (coefficient u i),
    (keys n).map (limit n a w)))

theorem request_eq :
    request n (Flat.vector x) (pack (vertex n) W) (pack (vertex n) N) =
      Tape.query (rowOrder n) (arcOrder n) (matrix N) (rhs (level W) x) (Optimize.width x) := by
  have hw : Flat.width (Flat.vector x) = Optimize.width x := Pricing.width_order _ _
  simp only [request,Tape.query,hw,keys_eq,Flat.arcs_eq,List.length_map,List.map_map,
    Function.comp_def,limit_eq,coefficient_eq,arcOrder]

theorem result_eq :
    Tape.solve (request n (Flat.vector x) (pack (vertex n) W) (pack (vertex n) N)) =
      Tape.response (arcOrder n) (run (solver standard) x (level W) N) := by
  rw [request_eq,Tape.solve_eq]
  rfl

end ATSP.Runtime.SplitLP
