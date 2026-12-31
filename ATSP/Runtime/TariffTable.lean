/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlatIndexLists
public import ATSP.Runtime.FlatInput

/-! # Numbered rows and columns for the second LP

The first pair of indices of a crossing variable describes its physical arc.
The final coordinate of either a height or crossing variable is the label of
its level family. The support rows and the budget use the actual first answer.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
@[expose] public section
namespace ATSP.Runtime.Pricing
open ATSP.Prices.Compact.TariffLP
open Flat (Key pairs triples)
open BoxLP (Order)

variable {n : ℕ}

def col : Col (Fin n) → Key
  | .inl (v,t) => (0,0,v.val,t.val)
  | .inr (.inl ((i,j),t)) => (1,i.val,j.val,t.val)
  | .inr (.inr v) => (2,0,0,v.val)

def row : Row (Fin n) → Key
  | .inl (v,t) => (0,0,v.val,t.val)
  | .inr (.inl (v,t)) => (1,0,v.val,t.val)
  | .inr (.inr (.inl (v,t))) => (2,0,v.val,t.val)
  | .inr (.inr (.inr (.inl ((i,j),t)))) => (3,i.val,j.val,t.val)
  | .inr (.inr (.inr (.inr (.inl ((i,j),t))))) => (4,i.val,j.val,t.val)
  | .inr (.inr (.inr (.inr (.inr (.inl (i,j)))))) => (5,0,i.val,j.val)
  | .inr (.inr (.inr (.inr (.inr (.inr ()))))) => (6,0,0,0)

def cols (n : ℕ) : List Key :=
  pairs 0 n ++ (triples 1 n ++ (List.range n).map fun i => (2,0,0,i))

def rows (n : ℕ) : List Key :=
  pairs 0 n ++ (pairs 1 n ++ (pairs 2 n ++ (triples 3 n ++
    (triples 4 n ++ (pairs 5 n ++ [(6,0,0,0)])))))

private theorem sum_items {U V : Type} [a : Order U] [b : Order V] :
    (inferInstance : Order (U ⊕ V)).items =
      a.items.map Sum.inl ++ b.items.map Sum.inr := rfl

private theorem prod_items {U V : Type} [a : Order U] [b : Order V] :
    (inferInstance : Order (U × V)).items = a.items.product b.items := rfl

private theorem fin_items (n : ℕ) :
    (inferInstance : Order (Fin n)).items = List.finRange n := rfl

private theorem range_eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

private theorem unit_items : (inferInstance : Order Unit).items = [()] := rfl

theorem cols_eq (n : ℕ) : cols n = (inferInstance : Order (Col (Fin n))).items.map col := by
  simp only [cols,pairs,triples,Col,Pair,Triple,sum_items,prod_items,fin_items,range_eq,
    List.product,List.map_append,List.map_flatMap,List.map_map,List.flatMap_map,List.flatMap_assoc,
    Function.comp_def,col]

theorem rows_eq (n : ℕ) : rows n = (inferInstance : Order (Row (Fin n))).items.map row := by
  simp only [rows,pairs,triples,Row,Pair,Triple,sum_items,prod_items,fin_items,unit_items,
    range_eq,List.product,List.map_append,List.map_flatMap,List.map_map,List.flatMap_map,List.flatMap_assoc,
    Function.comp_def,List.map_cons,List.map_nil,row]

def val (n : ℕ) (l : List ℚ) (u v : ℕ) := (l[u*n+v]?).getD 0

def ind (a b : ℕ) : ℚ := if a = b then 1 else 0

def unitAt (j : Key) (tag i k t : ℕ) : ℚ := if j = (tag,i,k,t) then 1 else 0

def supported (a b : ℕ) (j : Key) : ℚ :=
  if j.1 = 1 then
    if (a,b) = (j.2.1,j.2.2.1) then 1 else 0
  else if j.1 = 2 then ind j.2.2.2 a - ind j.2.2.2 b else 0

def last (s t : ℕ) (j : Key) : ℚ :=
  -(if j.1 = 0 then ind j.2.2.1 j.2.2.2
    else if j.1 = 1 then 0 else ind j.2.2.2 s - ind j.2.2.2 t)

def coeff (n s t : ℕ) (l : List ℚ) (i j : Key) : ℚ :=
  let u := i.2.1
  let v := i.2.2.1
  let w := i.2.2.2
  if i.1 = 0 then -(unitAt j 0 0 v w)
  else if i.1 = 1 then unitAt j 0 0 v w - unitAt j 0 0 w w
  else if i.1 = 2 then (if v = s ∨ v = t then unitAt j 0 0 v w else 0)
  else if i.1 = 3 then -(unitAt j 1 u v w)
  else if i.1 = 4 then unitAt j 0 0 v w - unitAt j 0 0 u w - unitAt j 1 u v w
  else if i.1 = 5 then (if 0 < val n l v w then supported v w j else 0)
  else last s t j

def target (n : ℕ) (j : Key) : ℚ :=
  -(if j.1 = 0 then (n : ℚ) + 1 else if j.1 = 1 then 1 else 0)

def total (n : ℕ) (c l : List ℚ) : ℚ :=
  ((pairs 0 n).map fun i => val n c i.2.2.1 i.2.2.2 * val n l i.2.2.1 i.2.2.2).sum

def right (n : ℕ) (c l : List ℚ) (q : ℚ) (i : Key) :=
  if i.1 = 5 then
    if 0 < val n l i.2.2.1 i.2.2.2 then val n c i.2.2.1 i.2.2.2 else 0
  else if i.1 = 6 then -q else 0

def balance (s t i : ℕ) := ind i s - ind i t

def digits (n s t : ℕ) (c l : List ℚ) :=
  Optimize.tariffLength n (Flat.width ((List.range n).map (balance s t)))
    (Flat.width c) (Flat.width l)

end ATSP.Runtime.Pricing
