/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.AssignmentTimeBuild
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Exact reconstruction of a numbered circulation from its rows -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.FlowTape
open ATSP.Machine Network

variable {U E : Type*} [Fintype E] {m l : ℕ} (C : Circuit U E)
    (u : U ≃ Fin m) (a : E ≃ Fin l)

def row (v : E) : Arc :=
  ((u (C.edge v).1).val,(u (C.edge v).2).val,C.low v,Flow.capacity C v,C.toll v)

def data : Input := (m,(List.finRange l).map fun i => row C u (a.symm i))

theorem length_data : (data C u a).2.length = l := by simp [data]

theorem get_arc (v : E) : arc (data C u a) (m + (a v).val) = row C u v := by
  simp [arc,data]

theorem scale_data : scale (data C u a) = Flow.scale C := by
  simp only [scale,data,Tape.denominator,List.map_map,Function.comp_def,row]
  rw [Tape.prod_order (List.nodup_finRange _) (fun i => List.mem_finRange i)]
  exact Fintype.prod_equiv a.symm _ _ fun _ => rfl

theorem sum_row (f : Arc → ℚ) :
    ((data C u a).2.map f).sum = ∑ v : E, f (row C u v) := by
  simp only [data,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ (List.nodup_finRange _),
    Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (List.mem_finRange i))]
  exact Fintype.sum_equiv a.symm _ _ fun _ => rfl

variable [DecidableEq U]

theorem balance_node (v : U) : balance (data C u a) (u v).val = (Flow.supply C v : ℚ) := by
  rw [balance,ite_eq_left (show (u v).val < (data C u a).1 from (u v).isLt),
    sum_row,sum_row,Flow.supply,Int.cast_neg,Flow.netAt_cast,Flow.netAt,neg_sub]
  simp only [row,Fin.val_inj,u.injective.eq_iff]

omit [Fintype E] [DecidableEq U] in
theorem node (v : U) :
    (Flow.numbering u a (.inl v)).val = (u v).val := rfl
omit [Fintype E] [DecidableEq U] in
theorem edge (v : E) :
    (Flow.numbering u a (.inr v)).val = m + (a v).val := rfl

omit [DecidableEq U] in
theorem size_data : (data C u a).1 = m := rfl

theorem cap_eq (v w : U ⊕ E) :
    (cap (data C u a) (Flow.numbering u a v).val (Flow.numbering u a w).val).num.natAbs =
      (Flow.matrix C).cap v w := by
  cases v <;> cases w <;>
    simp [cap,node,edge,size_data,get_arc,row,Fin.val_inj,Flow.matrix,Flow.subdivide,
      Nat.not_le.mpr (Fin.isLt _)] <;> split <;> simp_all

theorem cost_eq (v w : U ⊕ E) :
    (cost (data C u a) (Flow.numbering u a v).val (Flow.numbering u a w).val).num =
      (Flow.matrix C).cost v w := by
  cases v <;> cases w <;>
    simp [cost,node,edge,size_data,get_arc,row,scale_data,← Flow.cost_eq,Flow.matrix,
      Nat.not_le.mpr (Fin.isLt _)]

theorem balance_eq (v : U ⊕ E) :
    (balance (data C u a) (Flow.numbering u a v).val).num = (Flow.matrix C).balance v := by
  cases v with
  | inl v => rw [node,balance_node,Rat.num_intCast]; rfl
  | inr v => simp [balance,edge,size_data,Flow.matrix]

end ATSP.Runtime.FlowTape
