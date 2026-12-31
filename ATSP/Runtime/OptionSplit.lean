/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionReach
public import ATSP.Runtime.SplitTime

/-! # Two-rank split with the auxiliary vertex in the first position -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine BoxLP
open Rank Deletion
open Pricing (ind unitAt)
open Flat (Key pairs arcs)
open SplitLP (Row keys rankOf limit coefficient matrix rhs request run atVisit request_time)

variable {n : ℕ}

def tag : Row (V n) → Key
  | .inl (i,j) => (0,0,(vertex n i),(vertex n j))
  | .inr (.inl (i,j)) => (1,0,(vertex n i),(vertex n j))
  | .inr (.inr i) => (2,0,0,(vertex n i))

@[instance_reducible] def rowOrder (n : ℕ) := (inferInstance : Order (Row (V n)))

def splitArc {n : ℕ} (a : V n × V n) : Key := (0,0,vertex n a.1,vertex n a.2)

theorem arcs_eq (n : ℕ) : arcs (n+1) = (arcOrder n).items.map splitArc := by
  change _ = ((order n).product (order n)).map splitArc
  simp only [arcs,pairs,range_eq,List.product,List.flatMap_map,List.map_flatMap,
    List.map_map,Function.comp_def,splitArc]

theorem keys_eq (n : ℕ) : keys (n+1) = (rowOrder n).items.map tag := by
  have he := range_eq n
  have ho : (rowOrder n).items =
      ((order n).product (order n)).map Sum.inl ++
      ((((order n).product (order n)).map Sum.inl ++
        (order n).map Sum.inr).map Sum.inr) := rfl
  simp only [keys,pairs,he,ho,List.product,List.map_append,List.map_flatMap,List.map_map,
    List.flatMap_map,Function.comp_def,tag]

variable (x : Amount (V n)) (W N : Finset (V n))

theorem rankOf_eq (i : V n) : rankOf (pack (vertex n) W) (vertex n i) = level W i := by
  simp [rankOf,level]

theorem limit_eq (i : Row (V n)) :
    limit (n+1) (vector x) (pack (vertex n) W) (tag i) = rhs (level W) x i := by
  rcases i with ⟨i,j⟩|⟨i,j⟩|i <;> simp [limit,rhs,tag,up,rankOf_eq,val_vector]

theorem coefficient_eq (i : Row (V n)) (j : V n × V n) :
    coefficient (pack (vertex n) N) (tag i) (splitArc j) = matrix N i j := by
  rcases j with ⟨a,b⟩
  have hm (v : V n) : (vertex n v) ∈ pack (vertex n) N ↔ v ∈ N := packed_mem (vertex n) _ v
  rcases i with ⟨i,j⟩|⟨i,j⟩|i <;>
    simp [coefficient,matrix,tag,splitArc,unitAt,ind,Pi.single_apply,hm,
      Prices.incidence,(vertex n).injective.eq_iff,neg_ite,eq_comm]

theorem request_eq :
    request (n+1) (vector x) (pack (vertex n) W) (pack (vertex n) N) =
      Tape.query (rowOrder n) (arcOrder n) (matrix N) (rhs (level W) x) (Optimize.width x) := by
  have hw : Flat.width (vector x) = Optimize.width x := by
    rw [vector_list]
    exact Pricing.width_order _ _
  simp only [request,Tape.query,hw,keys_eq,arcs_eq,List.length_map,List.map_map,
    Function.comp_def,limit_eq,coefficient_eq,arcOrder]

theorem result_eq :
    Tape.solve (request (n+1) (vector x) (pack (vertex n) W) (pack (vertex n) N)) =
      Tape.response (arcOrder n) (run (solver standard) x (level W) N) := by
  rw [request_eq,Tape.solve_eq]
  rfl

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x : ∀ t, Amount (V (n t))} {W S : ∀ t, Finset (V (n t))}

/-- The failed-query branch agrees with the functional fallback even for
a region that has not yet been reached. -/
theorem atVisit_time (hx : HasGraph e x) (hw : HasVertices e W) (hs : HasVertices e S) :
    HasGraph e (fun t => atVisit (solver standard) (x t) (S t) (W t)) := by
  have ans := (request_time (hx.fst.plus (.const 1)) hx.snd hw (hw.diff hs)).call Tape.solve_time
  refine hx.fst.pair ?_
  have z := hx.snd.select (fun _ _ => (0 : ℚ)) (.const 0)
  apply (ans.fst.test.branch ans.snd z).congr
  intro t
  dsimp only
  rw [result_eq]
  unfold atVisit
  cases run (solver standard) (x t) (Deletion.level (W t)) (W t \ S t) with
  | none => simp only [Tape.response,Bool.false_eq_true,ite_false,Option.getD_none,vector_list,List.map_map]; rfl
  | some y => rw [vector_list,vector_list]; rfl

end ATSP.Runtime.OptionTape
