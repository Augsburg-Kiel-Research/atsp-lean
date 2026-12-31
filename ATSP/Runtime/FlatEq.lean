/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlatTable
public import ATSP.Runtime.Initial

/-! # The generated query has the precise LP ordering used by Initial -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1800000
@[expose] public section
namespace ATSP.Runtime.Flat
open BoxLP Prices

variable {n : ℕ} (c : DirectedMetric (Fin n)) (s t : Fin n)

def formulation (s t : Fin n) :=
  Compact.initial {s,t} (terminals s t)

@[instance_reducible] def rowOrder (n : ℕ) := (inferInstance : Order (Compact.Row (Fin n)))
@[instance_reducible] def colOrder (n : ℕ) := (inferInstance : Order (Compact.Col (Fin n)))

theorem objectives_eq : objectives (flat c s t) =
    (colOrder n).items.map (Bound.Capped.objective c) := by
  simp only [objectives,flat,cols_eq,List.map_map,Function.comp_def,cost_eq,colOrder]

theorem amounts_eq : amounts (flat c s t) =
    (rowOrder n).items.map (formulation s t).rhs := by
  simp only [amounts,flat,rows_eq,List.map_map,Function.comp_def,right_eq,rowOrder,formulation]

theorem equations_eq : equations (flat c s t) =
    (rowOrder n).items.map fun i => (colOrder n).items.map ((formulation s t).matrix i) := by
  simp only [equations,coefficients,flat,rows_eq,cols_eq,List.map_map,Function.comp_def,
    coeff_eq,rowOrder,colOrder,formulation]

theorem units_eq {α : Type} (l : List α) (f : α → Compact.Col (Fin n)) :
    units n (l.map fun i => col (f i)) =
      l.map fun i => (colOrder n).items.map (Pi.single (f i) (1 : ℚ)) := by
  simp only [units,cols_eq,List.map_map,Function.comp_def,unit,col_injective.eq_iff,
    colOrder]
  congr 1
  funext i
  congr 1
  funext j
  simp only [Pi.single_apply]

theorem units_cols :
    units n (cols n) = (colOrder n).items.map fun i =>
      (colOrder n).items.map (Pi.single i (1 : ℚ)) := by
  rw [cols_eq]
  exact units_eq (colOrder n).items id

theorem units_arcs :
    units n (arcs n) = (inferInstance : Order (Fin n × Fin n)).items.map fun i =>
      (colOrder n).items.map (Pi.single (Compact.arc i) (1 : ℚ)) := by
  rw [arcs_eq]
  exact units_eq _ Compact.arc

theorem build_eq :
    build (flat c s t) = Tape.problem
      (inferInstance : Order (Bound.Capped.Row (Fin n))) (colOrder n)
      (Bound.Capped.matrix {s,t} (terminals s t)) (Bound.Capped.rhs {s,t} (terminals s t))
      (Bound.Capped.objective c)
      (Bound.Capped.width (Fintype.card (Fin n)) (Optimize.width (arcCost c))) := by
  simp only [build,equations_eq,amounts_eq,objectives_eq]
  have expansion : (inferInstance : Order (Bound.Capped.Row (Fin n))).items =
      (((rowOrder n).items.map Sum.inl ++
        ((rowOrder n).items.map Sum.inl ++ (colOrder n).items.map Sum.inr).map
          Sum.inr).map Sum.inl ++
         (inferInstance : Order (Fin n × Fin n)).items.map Sum.inr) := rfl
  simp only [flat,units_cols,units_arcs,width_eq,Fintype.card_fin,Tape.problem, expansion]
  simp only [cols_eq,arcs_eq,Bound.Capped.matrix,Bound.Capped.rhs,Bound.stack,Bound.right,
    rowOrder,colOrder,formulation,List.map_append,List.map_map,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr,Fintype.card_fin]
  rfl

end ATSP.Runtime.Flat
