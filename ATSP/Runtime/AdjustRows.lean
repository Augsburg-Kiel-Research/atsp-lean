/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptimizeBatch
public import ATSP.Runtime.SplitTime
public import ATSP.Runtime.EulerReverse
public import ATSP.Runtime.VisitCost

/-! # Numbered equations for the independent subtree adjustments -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Adjust
open ATSP.Machine Reach BoxLP Compact Rank Finset
open Pricing (vertex val val_vector val_time ind ind_time unitAt unit_time HasVertices)
open Flat (Key row col rowOrder colOrder)

def flux (tag q v : ℕ) (j : Key) :=
  if j.1 = tag then
    if j.2.1 = q then ind v j.2.2.1 - ind v j.2.2.2 else 0
  else 0

def coefficient (U : List ℕ) (i j : Key) : ℚ :=
  let q := i.2.1
  let a := i.2.2.1
  let b := i.2.2.2
  if i.1 = 0 then flux 0 0 b j else
  if i.1 = 1 then (if a ∈ U ∧ b ∈ U then 0 else unitAt j 0 0 a b) else
  if i.1 = 2 then unitAt j 1 0 a b + unitAt j 0 0 a b else
  if i.1 = 3 then unitAt j 2 q a b + unitAt j 3 q a b - unitAt j 1 0 a b
  else (if b ∈ U then -(flux 2 a b j) else 0) - unitAt j 4 0 a b

def limit (n : ℕ) (U : List ℕ) (x y d : List ℚ) (w : ℚ) (i : Key) :=
  let a := i.2.2.1
  let b := i.2.2.2
  if i.1 = 0 then (d[b]?).getD 0 else
  if i.1 = 1 then (if a ∈ U ∧ b ∈ U then 0 else val n y a b) else
  if i.1 = 2 then val n x a b else
  if i.1 = 3 then 0 else if b ∈ U then (if b = a then w else 0) else 0

variable {n : ℕ} (T : Finset (Fin n)) (x y : Amount (Fin n)) (w : ℚ)

private theorem single (i j : Col (Fin n)) :
    (Pi.single i (1 : ℚ) : Col (Fin n) → ℚ) j = if col j = col i then 1 else 0 := by
  simp only [Pi.single_apply,Flat.col_injective.eq_iff]

private theorem arc_flux (v : Fin n) (j : Col (Fin n)) :
    Input.flux arc v j = flux 0 0 v.val (col j) := by
  rcases j with ⟨a,b⟩|⟨a,b⟩|⟨q,a,b⟩|⟨q,a,b⟩|⟨a,b⟩ <;>
    simp [Input.flux,Finset.sum_apply,Pi.single_apply,arc,col,flux,ind,Prices.incidence,
      Fin.val_inj]

private theorem flow_flux (r v : Fin n) (j : Col (Fin n)) :
    Input.flux (flow r) v j = flux 2 r.val v.val (col j) := by
  rcases j with ⟨a,b⟩|⟨a,b⟩|⟨q,a,b⟩|⟨q,a,b⟩|⟨a,b⟩ <;>
    simp [Input.flux,Finset.sum_apply,Pi.single_apply,flow,col,flux,ind,Fin.val_inj]
  by_cases h : q = r <;> simp [h,Prices.incidence]

private theorem occurs (i : Fin n) : i.val ∈ pack (vertex n) T ↔ i ∈ T :=
  packed_mem (vertex n) T i

private theorem receipt_eq (a b : Fin n) (j : Col (Fin n)) :
    (subtree T x y w).receipt a b j =
      if b.val ∈ pack (vertex n) T then -(flux 2 a.val b.val (col j)) else 0 := by
  by_cases h : b ∈ T <;> simp [Input.receipt,subtree,occurs,h,flow_flux]

theorem coefficient_eq (i : Row (Fin n)) (j : Col (Fin n)) :
    coefficient (pack (vertex n) T) (row i) (col j) = (subtree T x y w).matrix i j := by
  rcases i with v|⟨a,b⟩|⟨a,b⟩|⟨q,a,b⟩|⟨a,b⟩
  · exact (arc_flux v j).symm
  · by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;>
      simp [coefficient,row,Input.matrix,subtree,single,arc,col,unitAt,Subtree.inside,occurs,ha,hb] <;> rfl
  · simp only [Input.matrix,Matrix.of_apply,Sum.elim_inr,Sum.elim_inl,Pi.add_apply,
      show (subtree T x y w).sign = 1 from rfl,single]
    rfl
  · simp only [Input.matrix,Matrix.of_apply,Sum.elim_inr,Sum.elim_inl,Pi.sub_apply,Pi.add_apply,single]
    rfl
  · simp only [Input.matrix,Matrix.of_apply,Sum.elim_inr,Pi.sub_apply,single,receipt_eq]
    rfl

theorem limit_eq (i : Row (Fin n)) :
    limit n (pack (vertex n) T) (Flat.vector x) (Flat.vector y)
      ((List.finRange n).map (div y)) w (row i) = (subtree T x y w).rhs i := by
  rcases i with v|⟨a,b⟩|⟨a,b⟩|⟨q,a,b⟩|⟨a,b⟩
  · simp [limit,row,Input.rhs,subtree,v.isLt]
  · by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;>
      simp [limit,row,Input.rhs,subtree,Subtree.inside,occurs,val_vector,ha,hb]
  · exact val_vector x a b
  · rfl
  · simp [limit,row,Input.rhs,Input.required,subtree,occurs,Fin.val_inj]

end ATSP.Runtime.Adjust
