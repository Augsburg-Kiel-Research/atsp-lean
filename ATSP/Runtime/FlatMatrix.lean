/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlatIndexLists
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
public import ATSP.Runtime.CompactPrograms
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Entry formulas for the compact initial LP on numbered vertices

The five row types are the vertex balances, loop locks, capacities,
per-target flow bounds and per-target receipts. For coincident terminals
the balance is zero and a single vertex is excluded from the receipt tests.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
@[expose] public section
namespace ATSP.Runtime.Flat
open Finset ATSP.Runtime.Compact

def point (j k : Key) (x : ℚ) : ℚ := if j = k then x else 0

def transfer (tag target v : ℕ) (j : Key) : ℚ :=
  if j.1 = tag then
    if j.2.1 = target then
      (if v = j.2.2.1 then 1 else 0) - (if v = j.2.2.2 then 1 else 0)
    else 0
  else 0

def internal (s t v : ℕ) (x : ℚ) : ℚ :=
  if v = s then 0 else if v = t then 0 else x

def coeff (s t : ℕ) (i j : Key) : ℚ :=
  let q := i.2.1
  let a := i.2.2.1
  let b := i.2.2.2
  if i.1 = 0 then transfer 0 0 b j else
  if i.1 = 1 then (if a = b then point j (0,0,a,b) 1 else 0) else
  if i.1 = 2 then point j (1,0,a,b) 1 + point j (0,0,a,b) (-1) else
  if i.1 = 3 then
    point j (2,q,a,b) 1 + point j (3,q,a,b) 1 - point j (1,0,a,b) 1
  else if i.1 = 4 then internal s t b (-(transfer 2 a b j)) - point j (4,0,a,b) 1
  else 0

def right (s t : ℕ) (i : Key) : ℚ :=
  let a := i.2.2.1
  let b := i.2.2.2
  if i.1 = 0 then (if b = s then 1 else 0) - (if b = t then 1 else 0)
  else if i.1 = 4 then internal s t b (if b = a then 1 else 0)
  else 0

variable {n : ℕ}

private theorem single (i j : Col (Fin n)) (x : ℚ) :
    (Pi.single i x : Col (Fin n) → ℚ) j = point (col j) (col i) x := by
  simp only [Pi.single_apply,point,col_injective.eq_iff]

private theorem arc_flux (v : Fin n) (j : Col (Fin n)) :
    Input.flux arc v j = transfer 0 0 v.val (col j) := by
  rcases j with ⟨a,b⟩|⟨a,b⟩|⟨q,a,b⟩|⟨q,a,b⟩|⟨a,b⟩ <;>
    simp [Input.flux,Finset.sum_apply,Pi.single_apply,arc,col,transfer,Prices.incidence,
      Fin.val_inj]

private theorem flow_flux (r v : Fin n) (j : Col (Fin n)) :
    Input.flux (flow r) v j = transfer 2 r.val v.val (col j) := by
  rcases j with ⟨a,b⟩|⟨a,b⟩|⟨q,a,b⟩|⟨q,a,b⟩|⟨a,b⟩ <;>
    simp [Input.flux,Finset.sum_apply,Pi.single_apply,flow,col,transfer,Fin.val_inj]
  by_cases h : q = r <;> simp [h,Prices.incidence]

private theorem inside (s t v : Fin n) (x : ℚ) :
    (if v ∈ (univ \ {s,t} : Finset (Fin n)) then x else 0) =
      internal s.val t.val v.val x := by
  by_cases hs : v = s <;> by_cases ht : v = t <;>
    simp only [internal,mem_sdiff,mem_insert,mem_singleton,mem_univ,Fin.val_inj,hs,ht] <;> simp

private theorem receipt_eq (s t a b : Fin n) (j : Col (Fin n)) :
    (initial {s,t} (Prices.terminals s t)).receipt a b j =
      internal s.val t.val b.val (-(transfer 2 a.val b.val (col j))) := by
  rw [← inside,Input.receipt]
  split
  · next e => rw [Pi.neg_apply,flow_flux,ite_eq_left (show b ∈ (univ \ {s,t}) from e)]
  · next e => rw [Pi.zero_apply,ite_eq_right (show b ∉ (univ \ {s,t}) from e)]

theorem coeff_eq (s t : Fin n) (i : Row (Fin n)) (j : Col (Fin n)) :
    coeff s.val t.val (row i) (col j) =
      (initial {s,t} (Prices.terminals s t)).matrix i j := by
  rcases i with v|⟨a,b⟩|⟨a,b⟩|⟨q,a,b⟩|⟨a,b⟩
  · exact (arc_flux v j).symm
  · simp [coeff,row,Fin.val_inj,Input.matrix,initial,ite_apply,single,arc,col]
  · simp only [Input.matrix,Matrix.of_apply,Sum.elim_inr,Sum.elim_inl,Pi.add_apply,single]
    rfl
  · simp only [Input.matrix,Matrix.of_apply,Sum.elim_inr,Sum.elim_inl,Pi.sub_apply,Pi.add_apply,single]
    rfl
  · simp only [Input.matrix,Matrix.of_apply,Sum.elim_inr,Pi.sub_apply,single,receipt_eq]
    rfl

theorem right_eq (s t : Fin n) (i : Row (Fin n)) :
    right s.val t.val (row i) = (initial {s,t} (Prices.terminals s t)).rhs i := by
  rcases i with v|⟨a,b⟩|⟨a,b⟩|⟨q,a,b⟩|⟨a,b⟩
  · simp [right,row,Input.rhs,initial,Prices.terminals,Fin.val_inj]
  · simp [right,row,Input.rhs,initial]
  · rfl
  · rfl
  · change _ = if b ∈ (univ \ {s,t} : Finset (Fin n)) then (if b = a then 1 else 0) else 0
    rw [inside]
    simp [right,row,Fin.val_inj]

open Turing.MultiTapeTM ComputableInPolyTime

section
variable {A : Type} {e : A ↪ List Bool} {j : A → Key}
    {s t a b : A → ℕ} {u v : A → ℚ}

private theorem chooseNat
    (ha : ComputableInPolyTime a e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hu : ComputableInPolyTime u e encRat) (hv : ComputableInPolyTime v e encRat) :
    ComputableInPolyTime (fun x => if a x = b x then u x else v x) e encRat :=
  ite_decide (unary_decide_eq ha hb) hu hv

private theorem point_time (hj : ComputableInPolyTime j e keyEnc)
    (tag : ℕ) (ht : ComputableInPolyTime t e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hb : ComputableInPolyTime b e encUnary) (w : ℚ) :
    ComputableInPolyTime (fun x => point (j x) (tag,t x,a x,b x) w) e encRat :=
  ite_decide (key_eq_time.comp (hj.prod ((const tag).prod (ht.prod (ha.prod hb)))))
    (const w) (const 0)

private theorem transfer_time (hj : ComputableInPolyTime j e keyEnc)
    (tag : ℕ) (ht : ComputableInPolyTime t e encUnary)
    (ha : ComputableInPolyTime a e encUnary) :
    ComputableInPolyTime (fun x => transfer tag (t x) (a x) (j x)) e encRat :=
  chooseNat hj.fst' (const tag)
    (chooseNat hj.snd'.fst' ht
      (rat_sub' (chooseNat ha hj.snd'.snd'.fst' (const 1) (const 0))
        (chooseNat ha hj.snd'.snd'.snd' (const 1) (const 0))) (const 0)) (const 0)

private theorem internal_time (hs : ComputableInPolyTime s e encUnary)
    (ht : ComputableInPolyTime t e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hu : ComputableInPolyTime u e encRat) :
    ComputableInPolyTime (fun x => internal (s x) (t x) (b x) (u x)) e encRat :=
  chooseNat hb hs (const 0) (chooseNat hb ht (const 0) hu)

end

theorem coeff_time :
    ComputableInPolyTime (fun z : (ℕ × ℕ) × Key × Key => coeff z.1.1 z.1.2 z.2.1 z.2.2)
      (encProd (encProd encUnary encUnary) (encProd keyEnc keyEnc)) encRat := by
  have ends := fst (encProd encUnary encUnary) (encProd keyEnc keyEnc)
  have ij := snd (encProd encUnary encUnary) (encProd keyEnc keyEnc)
  have i := ij.fst'
  have j := ij.snd'
  have a := i.snd'.snd'.fst'
  have b := i.snd'.snd'.snd'
  have q := i.snd'.fst'
  have pair := point_time j 0 (const 0) a b
  have capacity := point_time j 1 (const 0) a b 1
  have bounds := rat_sub' (rat_add' (point_time j 2 q a b 1) (point_time j 3 q a b 1)) capacity
  have receipt := rat_sub'
    (internal_time ends.fst' ends.snd' b (rat_neg' (transfer_time j 2 a b)))
    (point_time j 4 (const 0) a b 1)
  exact chooseNat i.fst' (const 0) (transfer_time j 0 (const 0) b)
    (chooseNat i.fst' (const 1) (chooseNat a b (pair 1) (const 0))
      (chooseNat i.fst' (const 2) (rat_add' capacity (pair (-1)))
        (chooseNat i.fst' (const 3) bounds
          (chooseNat i.fst' (const 4) receipt (const 0)))))

theorem right_time :
    ComputableInPolyTime (fun z : (ℕ × ℕ) × Key => right z.1.1 z.1.2 z.2)
      (encProd (encProd encUnary encUnary) keyEnc) encRat := by
  have ends := fst (encProd encUnary encUnary) keyEnc
  have i := snd (encProd encUnary encUnary) keyEnc
  have a := i.snd'.snd'.fst'
  have b := i.snd'.snd'.snd'
  have bal := rat_sub' (chooseNat b ends.fst' (const 1) (const 0))
    (chooseNat b ends.snd' (const 1) (const 0))
  have target := internal_time ends.fst' ends.snd' b (chooseNat b a (const 1) (const 0))
  exact chooseNat i.fst' (const 0) bal (chooseNat i.fst' (const 4) target (const 0))

end ATSP.Runtime.Flat
