/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionVisit
public import ATSP.Runtime.AdjustSolver

/-! # Compact LP indices for the return arc -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine BoxLP
namespace Correction
open Flat (Key pairs triples arcs cols rows units unit)

variable {n : ℕ}

def col : Compact.Col (V n) → Key
  | .inl (i,j) => (0,0,(vertex n i),(vertex n j))
  | .inr (.inl (i,j)) => (1,0,(vertex n i),(vertex n j))
  | .inr (.inr (.inl (t,i,j))) => (2,(vertex n t),(vertex n i),(vertex n j))
  | .inr (.inr (.inr (.inl (t,i,j)))) => (3,(vertex n t),(vertex n i),(vertex n j))
  | .inr (.inr (.inr (.inr (i,j)))) => (4,0,(vertex n i),(vertex n j))

def row : Compact.Row (V n) → Key
  | .inl i => (0,0,0,(vertex n i))
  | .inr (.inl (i,j)) => (1,0,(vertex n i),(vertex n j))
  | .inr (.inr (.inl (i,j))) => (2,0,(vertex n i),(vertex n j))
  | .inr (.inr (.inr (.inl (t,i,j)))) => (3,(vertex n t),(vertex n i),(vertex n j))
  | .inr (.inr (.inr (.inr (t,i)))) => (4,0,(vertex n t),(vertex n i))

theorem col_injective {n : ℕ} : Function.Injective (@col n) := by
  rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b⟩) (⟨d,e⟩|⟨d,e⟩|⟨d,e,f⟩|⟨d,e,f⟩|⟨d,e⟩) <;>
    simp [col,(vertex n).injective.eq_iff]

private theorem sum_items {U V : Type} [a : BoxLP.Order U] [b : BoxLP.Order V] :
    (inferInstance : BoxLP.Order (U ⊕ V)).items =
      a.items.map Sum.inl ++ b.items.map Sum.inr := rfl

private theorem prod_items {U V : Type} [a : BoxLP.Order U] [b : BoxLP.Order V] :
    (inferInstance : BoxLP.Order (U × V)).items = a.items.product b.items := rfl

private theorem fin_items (n : ℕ) :
    (inferInstance : BoxLP.Order (V n)).items = order n := rfl

theorem cols_eq (n : ℕ) :
    cols (n+1) = (inferInstance : BoxLP.Order (Compact.Col (V n))).items.map col := by
  simp only [cols,arcs,pairs,triples,Compact.Col,Compact.Arc,sum_items,prod_items,fin_items,
    range_eq,List.product,List.map_append,List.map_flatMap,List.map_map,List.flatMap_map,
    Function.comp_def,col]

theorem rows_eq (n : ℕ) :
    Flat.rows (n+1) = (inferInstance : BoxLP.Order (Compact.Row (V n))).items.map row := by
  simp only [Flat.rows,pairs,triples,Compact.Row,Compact.Arc,sum_items,prod_items,fin_items,
    range_eq,List.product,List.map_append,List.map_flatMap,List.map_map,List.flatMap_map,
    Function.comp_def,row]

@[instance_reducible] def rowOrder (n : ℕ) := (inferInstance : Order (Compact.Row (V n)))
@[instance_reducible] def colOrder (n : ℕ) := (inferInstance : Order (Compact.Col (V n)))

theorem units_eq {α : Type} (l : List α) (f : α → Compact.Col (V n)) :
    units (n+1) (l.map fun i => col (f i)) =
      l.map fun i => (colOrder n).items.map (Pi.single (f i) (1 : ℚ)) := by
  simp only [units,cols_eq,List.map_map,Function.comp_def,unit,col_injective.eq_iff,
    colOrder]
  congr 1
  funext i
  congr 1
  funext j
  simp only [Pi.single_apply]

theorem units_cols :
    units (n+1) (cols (n+1)) = (colOrder n).items.map fun i =>
      (colOrder n).items.map (Pi.single i (1 : ℚ)) := by
  rw [cols_eq]
  exact units_eq (colOrder n).items id

end Correction

end ATSP.Runtime.OptionTape
