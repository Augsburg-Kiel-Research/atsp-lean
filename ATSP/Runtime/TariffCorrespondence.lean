/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.TariffTable
public import ATSP.Runtime.FlatPrimal
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.List.RowMajorFinRange

/-! # Exact correspondence with the ordered pricing query -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 2400000
@[expose] public section
namespace ATSP.Runtime.Pricing
open Prices (arcCost terminals incidence)
open Prices.Compact.TariffLP BoxLP

variable {n : ℕ} (c : DirectedMetric (Fin n)) (x : Amount (Fin n)) (s t : Fin n)

theorem val_vector (i j : Fin n) : val n (Flat.vector x) i.val j.val = x (i,j) := by
  let f := fun i j => x (i,j)
  have he : Flat.vector x = (List.finRange n).flatMap (fun i => (List.finRange n).map (f i)) := by
    change ((List.finRange n).product (List.finRange n)).map x = _
    simp only [List.product,List.map_flatMap,List.map_map,Function.comp_def,f]
  have h : i.val*n + j.val < (Flat.vector x).length := by
    rw [Flat.vector,List.length_map,Order.length,Fintype.card_prod,Fintype.card_fin]
    exact List.mul_add_lt_sq i.isLt j.isLt
  rw [he] at h
  rw [val,he,List.getElem?_eq_getElem h]
  exact List.getElem_flatMap_finRange f i j h

theorem val_entries (i j : Fin n) : val n (MetricTape.entries c) i.val j.val = c.cost i j := by
  rw [val,MetricTape.read]
  rfl

theorem term_eq (i : Fin n) : balance s.val t.val i.val = terminals s t i := by
  simp [balance,ind,terminals,Fin.val_inj]

theorem total_eq :
    total n (MetricTape.entries c) (Flat.vector x) = arcCost c ⬝ᵥ x := by
  let r := (inferInstance : Order (Fin n × Fin n))
  have hu : r.items.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (r.full i)
  rw [total,show Flat.pairs 0 n = Flat.arcs n from rfl,Flat.arcs_eq,List.map_map]
  rw [dotProduct,← hu,List.sum_toFinset _ r.nodup]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨i,j⟩ _
  exact congrArg₂ (· * ·) (val_entries c i j) (val_vector x i j)

theorem target_eq (j : Col (Fin n)) : target n (col j) = objective (Fin n) j := by
  rcases j with ⟨v,u⟩|⟨⟨a,b⟩,u⟩|v <;> simp [col,target,objective]

theorem right_eq (i : Row (Fin n)) :
    right n (MetricTape.entries c) (Flat.vector x)
      (total n (MetricTape.entries c) (Flat.vector x)) (row i) =
      rhs (arcCost c) x i := by
  rcases i with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨⟨a,b⟩,u⟩|⟨⟨a,b⟩,u⟩|⟨a,b⟩|u <;>
    simp [right,row,rhs,total_eq,val_vector,val_entries,arcCost]

private theorem single (i j : Col (Fin n)) :
    (Pi.single i (1 : ℚ) : Col (Fin n) → ℚ) j =
      unitAt (col j) (col i).1 (col i).2.1 (col i).2.2.1 (col i).2.2.2 := by
  have inj : Function.Injective (@col n) := by
    rintro (⟨a,b⟩|⟨⟨a,b⟩,d⟩|a) (⟨e,f⟩|⟨⟨e,f⟩,g⟩|e) <;> simp [col,Fin.ext_iff,and_assoc]
  simp [Pi.single_apply,unitAt,inj.eq_iff]

theorem coeff_eq (i : Row (Fin n)) (j : Col (Fin n)) :
    coeff n s.val t.val (Flat.vector x) (row i) (col j) =
      matrix {s,t} (terminals s t) x i j := by
  rcases i with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨⟨a,b⟩,u⟩|⟨⟨a,b⟩,u⟩|⟨a,b⟩|u
  · simp only [matrix,Matrix.of_apply,Sum.elim_inl,Pi.neg_apply,single]
    rfl
  · simp only [matrix,Matrix.of_apply,Sum.elim_inr,Sum.elim_inl,Pi.sub_apply,single]
    rfl
  · simp [matrix,row,coeff,ite_apply,single,height,col,Fin.val_inj]
  · simp only [matrix,Matrix.of_apply,Sum.elim_inr,Sum.elim_inl,Pi.neg_apply,single]
    rfl
  · simp only [matrix,Matrix.of_apply,Sum.elim_inr,Sum.elim_inl,Pi.sub_apply,single]
    rfl
  · rcases j with ⟨v,w⟩|⟨⟨v,w⟩,r⟩|v <;>
      simp [matrix,row,coeff,support,supported,ite_apply,col,ind,incidence,val_vector,Fin.val_inj]
  · rcases j with ⟨v,w⟩|⟨⟨v,w⟩,r⟩|v <;>
      simp [matrix,row,coeff,budget,last,col,ind,terminals,Fin.val_inj]

theorem width_order {I : Type} [Fintype I] (r : Order I) (y : I → ℚ) :
    Flat.width (r.items.map y) = Optimize.width y := by
  apply Nat.le_antisymm
  · apply Flat.width_le.mpr
    intro q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact Finset.le_sup (f := fun i => Flat.entry (y i)) (Finset.mem_univ _)
  · apply Finset.sup_le
    exact fun i _ => (Flat.width_le.mp le_rfl) _ (List.mem_map.mpr ⟨i,r.full i,rfl⟩)

theorem digits_eq : digits n s.val t.val (MetricTape.entries c) (Flat.vector x) =
    Optimize.tariffLength (Fintype.card (Fin n)) (Optimize.width (terminals s t))
      (Optimize.width (arcCost c)) (Optimize.width x) := by
  have he : (List.range n).map (balance s.val t.val) =
      (finOrder n).items.map (terminals s t) := by
    apply List.ext_getElem (by simp [finOrder])
    intro i hi hj
    simp [finOrder,balance,ind,terminals,Fin.ext_iff]
  rw [digits,he,width_order,Flat.width_eq,Flat.vector,width_order,Fintype.card_fin]

abbrev Data := Flat.Instance × List ℚ

def build (z : Data) : Tape.Program :=
  let n := z.1.1.1
  let s := z.1.1.2.1
  let t := z.1.1.2.2
  let c := z.1.2
  let l := z.2
  ((digits n s t c l,(cols n).map (target n)),
    ((rows n).map (fun i => (cols n).map (coeff n s t l i)),
      (rows n).map (right n c l (total n c l))))

@[instance_reducible] def rowOrder (n : ℕ) := (inferInstance : Order (Row (Fin n)))
@[instance_reducible] def colOrder (n : ℕ) := (inferInstance : Order (Col (Fin n)))

theorem build_eq :
    build (Flat.flat c s t,Flat.vector x) =
    Tape.problem (rowOrder n) (colOrder n) (matrix {s,t} (terminals s t) x)
      (rhs (arcCost c) x) (objective (Fin n))
      (Optimize.tariffLength (Fintype.card (Fin n)) (Optimize.width (terminals s t))
        (Optimize.width (arcCost c)) (Optimize.width x)) := by
  simp only [build,Flat.flat,Tape.problem,cols_eq,rows_eq,List.map_map,Function.comp_def,
    digits_eq,coeff_eq,target_eq,right_eq,rowOrder,colOrder]

theorem maximize_eq :
    Tape.maximize (build (Flat.flat c s t,Flat.vector x)) =
      Tape.response (colOrder n) (Optimize.tariff (solver standard) {s,t} (terminals s t)
        (arcCost c) x (Optimize.width (terminals s t)) (Optimize.width (arcCost c))
        (Optimize.width x)) := by
  rw [build_eq,Tape.maximize_eq]
  rfl

end ATSP.Runtime.Pricing
