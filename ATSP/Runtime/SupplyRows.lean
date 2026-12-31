/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Pivot
public import ATSP.Runtime.SplitTime

/-! # A common row generator for the pivot and seed programs

Both programs use arc columns, two box rows per arc and two signed
divergence rows per vertex. A seed uses all divergence rows and
maximizes retained cost. A pivot uses only the rows of its block.
-/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000
@[expose] public section
namespace ATSP.Runtime.SupplyTape
open ATSP.Machine BoxLP Pricing
open SeedLP (Row)
open Flat (Key pairs arcs)
open SplitLP (arcOrder)

variable {n : ℕ}

def tag : Row (Fin n) → Key
  | .inl (i,j) => (0,0,i.val,j.val)
  | .inr (.inl (i,j)) => (1,0,i.val,j.val)
  | .inr (.inr (.inl i)) => (2,0,0,i.val)
  | .inr (.inr (.inr i)) => (3,0,0,i.val)

def keys (n : ℕ) :=
  pairs 0 n ++ (pairs 1 n ++ ((List.range n).map (fun i => (2,0,0,i)) ++
    (List.range n).map (fun i => (3,0,0,i))))

@[instance_reducible] def order (n : ℕ) := (inferInstance : Order (Row (Fin n)))

theorem keys_eq (n : ℕ) : keys n = (order n).items.map tag := by
  have he : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  have ho : (order n).items =
      ((List.finRange n).product (List.finRange n)).map Sum.inl ++
      ((((List.finRange n).product (List.finRange n)).map Sum.inl ++
        (((List.finRange n).map Sum.inl ++
          (List.finRange n).map Sum.inr).map Sum.inr)).map Sum.inr) := rfl
  simp only [keys,pairs,he,ho,List.product,List.map_append,List.map_flatMap,List.map_map,
    List.flatMap_map,Function.comp_def,tag]

def coefficient (U : List ℕ) (i j : Key) :=
  let v := i.2.2.2
  let c := unitAt j 0 0 i.2.2.1 v
  let d := ind v j.2.2.1 - ind v j.2.2.2
  if i.1 = 0 then c else if i.1 = 1 then -c else
    if v ∈ U then (if i.1 = 2 then d else -d) else 0

def pivotLimit (n : ℕ) (x : List ℚ) (v : ℕ) (i : Key) : ℚ :=
  if i.1 = 0 then val n x i.2.2.1 i.2.2.2 else if i.1 = 1 then 0 else
    if i.2.2.2 = v then (if i.1 = 2 then -1 else 1) else 0

def seedLimit (n : ℕ) (x : List ℚ) (U : List ℕ) (i : Key) : ℚ :=
  if i.1 = 0 ∧ i.2.2.1 ∈ U ∧ i.2.2.2 ∈ U then val n x i.2.2.1 i.2.2.2 else 0

variable (x : Amount (Fin n)) (T : Finset (Fin n)) (v : Fin n) (c : DirectedMetric (Fin n))

theorem pivotLimit_eq (i : Row (Fin n)) :
    pivotLimit n (Flat.vector x) v.val (tag i) = Pivot.rhs x v i := by
  rcases i with ⟨i,j⟩|⟨i,j⟩|i|i <;> simp [pivotLimit,Pivot.rhs,tag,Fin.ext_iff,val_vector]

theorem seedLimit_eq (i : Row (Fin n)) :
    seedLimit n (Flat.vector x) (pack (vertex n) T) (tag i) = SeedLP.rhs T x i := by
  have hm (i : Fin n) : i.val ∈ pack (vertex n) T ↔ i ∈ T := packed_mem (vertex n) _ i
  rcases i with ⟨i,j⟩|⟨i,j⟩|i|i <;> simp [seedLimit,SeedLP.rhs,tag,val_vector,hm]

theorem pivot_eq (i : Row (Fin n)) (j : Fin n × Fin n) :
    coefficient (pack (vertex n) T) (tag i) (Flat.col (Compact.arc j)) = Pivot.matrix T i j := by
  rcases j with ⟨a,b⟩
  have hm (i : Fin n) : i.val ∈ pack (vertex n) T ↔ i ∈ T := packed_mem (vertex n) _ i
  rcases i with ⟨i,j⟩|⟨i,j⟩|i|i <;>
    simp [coefficient,Pivot.matrix,tag,Flat.col,Compact.arc,unitAt,ind,Pi.single_apply,hm,
      Prices.incidence,Fin.ext_iff,neg_ite,eq_comm]

theorem seed_eq (i : Row (Fin n)) (j : Fin n × Fin n) :
    coefficient (List.range n) (tag i) (Flat.col (Compact.arc j)) = SeedLP.matrix (Fin n) i j := by
  rcases j with ⟨a,b⟩
  rcases i with ⟨i,j⟩|⟨i,j⟩|i|i <;>
    simp [coefficient,SeedLP.matrix,tag,Flat.col,Compact.arc,unitAt,ind,Pi.single_apply,
      Prices.incidence,Fin.ext_iff,neg_ite,eq_comm]

def rows (n : ℕ) (u : List ℕ) := (keys n).map fun i => (arcs n).map (coefficient u i)

def pivot (n : ℕ) (a : List ℚ) (u : List ℕ) (v : ℕ) : Tape.Query :=
  (((arcs n).length,Flat.width a),(rows n u,(keys n).map (pivotLimit n a v)))

def seed (n : ℕ) (a : List ℚ) (u : List ℕ) (c : List ℚ) : Tape.Program :=
  ((Flat.width a + Flat.width c,c),(rows n (List.range n),(keys n).map (seedLimit n a u)))

theorem pivot_result :
    Tape.solve (pivot n (Flat.vector x) (pack (vertex n) T) v.val) =
      Tape.response (arcOrder n) (Pivot.run (solver standard) x T v) := by
  have hw : Flat.width (Flat.vector x) = Optimize.width x := Pricing.width_order _ _
  have he : pivot n (Flat.vector x) (pack (vertex n) T) v.val =
      Tape.query (order n) (arcOrder n) (Pivot.matrix T) (Pivot.rhs x v) (Optimize.width x) := by
    simp only [pivot,rows,Tape.query,hw,keys_eq,Flat.arcs_eq,List.length_map,List.map_map,
      Function.comp_def,pivotLimit_eq,pivot_eq,arcOrder]
  rw [he,Tape.solve_eq]
  rfl

theorem seed_result :
    Tape.maximize (seed n (Flat.vector x) (pack (vertex n) T) (MetricTape.entries c)) =
      Tape.response (arcOrder n) (SeedLP.run (solver standard) T x c) := by
  have hw : Flat.width (Flat.vector x) = Optimize.width x := Pricing.width_order _ _
  have he : seed n (Flat.vector x) (pack (vertex n) T) (MetricTape.entries c) =
      Tape.problem (order n) (arcOrder n) (SeedLP.matrix (Fin n)) (SeedLP.rhs T x)
        (Prices.arcCost c) (Optimize.width x + Optimize.width (Prices.arcCost c)) := by
    simp only [seed,rows,Tape.problem,hw,Flat.width_eq,keys_eq,Flat.arcs_eq,List.map_map,
      Function.comp_def,seedLimit_eq,seed_eq,arcOrder]
    have hc : (inferInstance : Order (Fin n × Fin n)).items.map (Prices.arcCost c) =
        MetricTape.entries c := by
      change ((List.finRange n).product (List.finRange n)).map (Prices.arcCost c) = _
      simp only [List.product,List.map_flatMap,List.map_map,Function.comp_def,Prices.arcCost,
        MetricTape.entries]
    rw [hc]
  rw [he,Tape.maximize_eq]
  rfl

end ATSP.Runtime.SupplyTape
