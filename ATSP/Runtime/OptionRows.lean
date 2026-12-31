/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionIndices

/-! # Subtree adjustment on the graph with a return vertex -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine BoxLP
namespace Correction
open Compact Rank Finset
open Pricing (ind unitAt)
open Flat (Key)
open Adjust (flux limit coefficient coefficient_time limit_time)

variable {n : ℕ} (T : Finset (V n)) (x y : Amount (V n)) (w : ℚ)

private theorem single (i j : Col (V n)) :
    (Pi.single i (1 : ℚ) : Col (V n) → ℚ) j = if col j = col i then 1 else 0 := by
  simp only [Pi.single_apply,col_injective.eq_iff]

private theorem arc_flux (v : V n) (j : Col (V n)) :
    Input.flux Compact.arc v j = flux 0 0 (vertex n v) (col j) := by
  rcases j with ⟨a,b⟩|⟨a,b⟩|⟨q,a,b⟩|⟨q,a,b⟩|⟨a,b⟩ <;>
    simp [Input.flux,Finset.sum_apply,Pi.single_apply,Compact.arc,col,flux,ind,Prices.incidence,
      (vertex n).injective.eq_iff]

private theorem flow_flux (r v : V n) (j : Col (V n)) :
    Input.flux (flow r) v j = flux 2 (vertex n r) (vertex n v) (col j) := by
  rcases j with ⟨a,b⟩|⟨a,b⟩|⟨q,a,b⟩|⟨q,a,b⟩|⟨a,b⟩ <;>
    simp [Input.flux,Finset.sum_apply,Pi.single_apply,flow,col,flux,ind,(vertex n).injective.eq_iff]
  by_cases h : q = r <;> simp [h,Prices.incidence]

private theorem receipt_eq (a b : V n) (j : Col (V n)) :
    (subtree T x y w).receipt a b j =
      if (vertex n b) ∈ pack (vertex n) T then -(flux 2 (vertex n a) (vertex n b) (col j)) else 0 := by
  by_cases h : b ∈ T <;> simp [Input.receipt,subtree,h,flow_flux]

theorem coefficient_eq (i : Row (V n)) (j : Col (V n)) :
    coefficient (pack (vertex n) T) (row i) (col j) = (subtree T x y w).matrix i j := by
  rcases i with v|⟨a,b⟩|⟨a,b⟩|⟨q,a,b⟩|⟨a,b⟩
  · exact (arc_flux v j).symm
  · by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;>
      simp [coefficient,row,Input.matrix,subtree,single,Compact.arc,col,unitAt,Subtree.inside,ha,hb] <;> rfl
  · simp only [Input.matrix,Matrix.of_apply,Sum.elim_inr,Sum.elim_inl,Pi.add_apply,
      show (subtree T x y w).sign = 1 from rfl,single]
    rfl
  · simp only [Input.matrix,Matrix.of_apply,Sum.elim_inr,Sum.elim_inl,Pi.sub_apply,Pi.add_apply,single]
    rfl
  · simp only [Input.matrix,Matrix.of_apply,Sum.elim_inr,Pi.sub_apply,single,receipt_eq]
    rfl

theorem limit_eq (i : Row (V n)) :
    limit (n+1) (pack (vertex n) T) (vector x) (vector y)
      ((order n).map (div y)) w (row i) = (subtree T x y w).rhs i := by
  rcases i with v|⟨a,b⟩|⟨a,b⟩|⟨q,a,b⟩|⟨a,b⟩
  · simp [limit,row,Input.rhs,subtree,order_eq,← equiv_val,(equiv n v).isLt]
  · by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;>
      simp [limit,row,Input.rhs,subtree,Subtree.inside,val_vector,ha,hb]
  · exact val_vector x a b
  · rfl
  · simp [limit,row,Input.rhs,Input.required,subtree,(vertex n).injective.eq_iff]

end Correction

end ATSP.Runtime.OptionTape
