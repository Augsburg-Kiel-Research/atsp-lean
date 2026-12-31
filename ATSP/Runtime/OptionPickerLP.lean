/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.SupplyTime
public import ATSP.Runtime.OptionGraph

/-! # The pivot LP on the subdivided graph

The extra vertex occupies slot zero. Both the row and column keys then
use precisely the numerical order of the existing supply solver.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape.ShortPick
open ATSP.Machine BoxLP
open SupplyTape (keys coefficient pivotLimit pivot rows)
open SeedLP (Row)
open Pricing (unitAt ind)
open Flat (Key pairs arcs)

variable {n : ℕ}

def tag : Row (V n) → Key
  | .inl (i,j) => (0,0,vertex n i,vertex n j)
  | .inr (.inl (i,j)) => (1,0,vertex n i,vertex n j)
  | .inr (.inr (.inl i)) => (2,0,0,vertex n i)
  | .inr (.inr (.inr i)) => (3,0,0,vertex n i)

def coordinate (a : V n × V n) : Key := (0,0,vertex n a.1,vertex n a.2)

abbrev rowOrder (n : ℕ) := (inferInstance : Order (Row (V n)))

theorem keys_eq (n : ℕ) : keys (n+1) = (rowOrder n).items.map tag := by
  have ho : (rowOrder n).items =
      ((order n).product (order n)).map Sum.inl ++
      ((((order n).product (order n)).map Sum.inl ++
        (((order n).map Sum.inl ++
          (order n).map Sum.inr).map Sum.inr)).map Sum.inr) := rfl
  simp only [keys,pairs,range_eq,ho,List.product,List.map_append,List.map_flatMap,List.map_map,
    List.flatMap_map,Function.comp_def,tag]

theorem arcs_eq (n : ℕ) : arcs (n+1) = (arcOrder n).items.map coordinate := by
  change _ = ((order n).product (order n)).map coordinate
  simp only [arcs,pairs,range_eq,List.product,List.map_flatMap,List.map_map,
    List.flatMap_map,Function.comp_def,coordinate]

variable (x : Amount (V n)) (T : Finset (V n)) (v : V n)

theorem limit_eq (i : Row (V n)) :
    pivotLimit (n+1) (vector x) (vertex n v) (tag i) = Pivot.rhs x v i := by
  rcases i with ⟨i,j⟩|⟨i,j⟩|i|i <;> simp [pivotLimit,Pivot.rhs,tag,val_vector]

theorem matrix_eq (i : Row (V n)) (j : V n × V n) :
    coefficient (pack (vertex n) T) (tag i) (coordinate j) = Pivot.matrix T i j := by
  rcases j with ⟨a,b⟩
  have hm (i : V n) : vertex n i ∈ pack (vertex n) T ↔ i ∈ T := packed_mem (vertex n) _ i
  rcases i with ⟨i,j⟩|⟨i,j⟩|i|i <;>
    simp [coefficient,Pivot.matrix,tag,coordinate,unitAt,ind,Pi.single_apply,hm,
      Prices.incidence,neg_ite,eq_comm]

theorem pivot_result :
    Tape.solve (pivot (n+1) (vector x) (pack (vertex n) T) (vertex n v)) =
      Tape.response (arcOrder n) (Pivot.run (solver standard) x T v) := by
  have hw : Flat.width (vector x) = Optimize.width x := by rw [vector_list,Pricing.width_order]
  have he : pivot (n+1) (vector x) (pack (vertex n) T) (vertex n v) =
      Tape.query (rowOrder n) (arcOrder n) (Pivot.matrix T) (Pivot.rhs x v) (Optimize.width x) := by
    simp only [pivot,SupplyTape.rows,Tape.query,hw,keys_eq,arcs_eq,List.length_map,List.map_map,
      Function.comp_def,limit_eq,matrix_eq]
  rw [he,Tape.solve_eq]
  rfl

theorem pivot_time {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x : ∀ t, Amount (V (n t))} {T : ∀ t, Finset (V (n t))} {v : ∀ t, V (n t)}
    (hx : HasGraph e x) (ht : HasVertices e T) (hv : Runs e (fun t => vertex (n t) (v t))) :
    Runs e (fun t => Tape.response (arcOrder (n t))
      (Pivot.run (solver standard) (x t) (T t) (v t))) := by
  have hn : Runs e (fun t => n t+1) := hx.fst.plus (.const 1)
  have rhs := (SupplyTape.keys_time hn).select
    (fun t => pivotLimit (n t+1) (vector (x t)) (vertex (n t) (v t)))
    (SupplyTape.pivotLimit_time hn.capture hx.snd.capture hv.capture Runs.slot)
  have z : Runs e (fun t => pivot (n t+1) (vector (x t))
      (pack (vertex (n t)) (T t)) (vertex (n t) (v t))) :=
    ((hn.call Flat.arcs_time).count.pair (hx.snd.call Flat.width_time)).pair
      ((SupplyTape.rows_time hn ht).pair rhs)
  exact (z.call Tape.solve_time).congr fun t => pivot_result (x t) (T t) (v t)

end ATSP.Runtime.OptionTape.ShortPick
