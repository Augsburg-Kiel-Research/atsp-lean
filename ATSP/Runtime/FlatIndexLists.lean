/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlatIndex
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Tactic.PolyTime

/-! # Enumerating compact LP indices on tapes

The order is the list order of the finite-index solver. Nested unary
ranges produce a row-major order for pairs and triples. The first
block of the column enumeration contains just the original arcs.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Flat
open Turing.MultiTapeTM ComputableInPolyTime

theorem col_injective {n : ℕ} : Function.Injective (@col n) := by
  rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b⟩) (⟨d,e⟩|⟨d,e⟩|⟨d,e,f⟩|⟨d,e,f⟩|⟨d,e⟩) <;>
    simp [col,Fin.ext_iff]

theorem row_injective {n : ℕ} : Function.Injective (@row n) := by
  rintro (a|⟨a,b⟩|⟨a,b⟩|⟨a,b,c⟩|⟨a,b⟩) (d|⟨d,e⟩|⟨d,e⟩|⟨d,e,f⟩|⟨d,e⟩) <;>
    simp [row,Fin.ext_iff]

def pairs (tag n : ℕ) : List Key :=
  (List.range n).flatMap fun i => (List.range n).map fun j => (tag,0,i,j)

def triples (tag n : ℕ) : List Key :=
  (List.range n).flatMap fun t =>
    (List.range n).flatMap fun i => (List.range n).map fun j => (tag,t,i,j)

def arcs (n : ℕ) := pairs 0 n

def cols (n : ℕ) : List Key :=
  arcs n ++ (pairs 1 n ++ (triples 2 n ++ (triples 3 n ++ pairs 4 n)))

def rows (n : ℕ) : List Key :=
  (List.range n).map (fun i => (0,0,0,i)) ++
    (pairs 1 n ++ (pairs 2 n ++ (triples 3 n ++ pairs 4 n)))

private theorem sum_items {U V : Type} [a : BoxLP.Order U] [b : BoxLP.Order V] :
    (inferInstance : BoxLP.Order (U ⊕ V)).items =
      a.items.map Sum.inl ++ b.items.map Sum.inr := rfl

private theorem prod_items {U V : Type} [a : BoxLP.Order U] [b : BoxLP.Order V] :
    (inferInstance : BoxLP.Order (U × V)).items = a.items.product b.items := rfl

private theorem fin_items (n : ℕ) :
    (inferInstance : BoxLP.Order (Fin n)).items = List.finRange n := rfl

private theorem range_eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem arcs_eq (n : ℕ) :
    arcs n = (inferInstance : BoxLP.Order (Fin n × Fin n)).items.map
      (fun e => col (Compact.arc e)) := by
  simp only [arcs,pairs,prod_items,fin_items,range_eq,List.product,List.map_flatMap,
    List.map_map,List.flatMap_map,Function.comp_def,Compact.arc,col]

theorem cols_eq (n : ℕ) :
    cols n = (inferInstance : BoxLP.Order (Compact.Col (Fin n))).items.map col := by
  simp only [cols,arcs,pairs,triples,Compact.Col,Compact.Arc,sum_items,prod_items,fin_items,
    range_eq,List.product,List.map_append,List.map_flatMap,List.map_map,List.flatMap_map,
    Function.comp_def,col]

theorem rows_eq (n : ℕ) :
    rows n = (inferInstance : BoxLP.Order (Compact.Row (Fin n))).items.map row := by
  simp only [rows,pairs,triples,Compact.Row,Compact.Arc,sum_items,prod_items,fin_items,
    range_eq,List.product,List.map_append,List.map_flatMap,List.map_map,List.flatMap_map,
    Function.comp_def,row]

theorem key_eq_time :
    ComputableInPolyTime (fun z : Key × Key => decide (z.1 = z.2))
      (encProd keyEnc keyEnc) encBool :=
  (fst keyEnc keyEnc).decide_eq' (snd _ _)

theorem pairs_time (tag : ℕ) : ComputableInPolyTime (pairs tag) encUnary (encList keyEnc) := by
  unfold keyEnc
  polytime [pairs]

theorem triples_time (tag : ℕ) : ComputableInPolyTime (triples tag) encUnary (encList keyEnc) := by
  unfold keyEnc
  polytime [triples]

theorem arcs_time : ComputableInPolyTime arcs encUnary (encList keyEnc) := pairs_time 0

private theorem append_time {a b : ℕ → List Key}
    (ha : ComputableInPolyTime a encUnary (encList keyEnc))
    (hb : ComputableInPolyTime b encUnary (encList keyEnc)) :
    ComputableInPolyTime (fun n => a n ++ b n) encUnary (encList keyEnc) :=
  (listAppend keyEnc).comp (ha.prod hb)

theorem cols_time : ComputableInPolyTime cols encUnary (encList keyEnc) :=
  append_time arcs_time (append_time (pairs_time 1) (append_time (triples_time 2)
    (append_time (triples_time 3) (pairs_time 4))))

theorem rows_time : ComputableInPolyTime rows encUnary (encList keyEnc) := by
  have t : ComputableInPolyTime (fun n => (List.range n).map (fun i => (0,0,0,i) : ℕ → Key))
      encUnary (encList keyEnc) := by
    unfold keyEnc
    polytime
  exact append_time t (append_time (pairs_time 1) (append_time (pairs_time 2)
    (append_time (triples_time 3) (pairs_time 4))))

end ATSP.Runtime.Flat
