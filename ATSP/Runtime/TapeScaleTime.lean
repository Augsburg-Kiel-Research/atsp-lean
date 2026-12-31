/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.TapeScale
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Clearing a whole rational inequality system in polynomial time

A single pass over the flattened input gives the common multiplier
by the certified denominator product. Two nested parameterized maps
then divide this multiplier by each denominator and multiply by the
corresponding signed numerator.
-/

set_option synthInstance.maxSize 4096
@[expose] public section
namespace ATSP.Runtime.Tape
open Finset Turing.MultiTapeTM ComputableInPolyTime Cslib.LinearAlgebra

theorem flatten_denominator (rows : List (List ℚ)) :
    denominator rows.flatten = (rows.map denominator).prod := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    rw [List.flatten_cons,List.map_cons,List.prod_cons,← ih]
    simp only [denominator,List.map_append,List.prod_append]

private theorem multiplier_flat (x : Rational) :
    multiplier x = rowDenomProd (x.1.flatten ++ x.2) := by
  have he (r : List ℚ) : rowDenomProd r = denominator r := by
    rw [rowDenomProd,denominator,List.prod_eq_foldl,List.foldl_map]
  rw [he,multiplier,← flatten_denominator]
  simp only [denominator,List.map_append,List.prod_append]

theorem multiplier_time : ComputableInPolyTime multiplier rationalEnc encNat := by
  have h : ComputableInPolyTime (fun x : Rational => x.1.flatten ++ x.2)
      rationalEnc (encList encRat) :=
    (listAppend encRat).comp (((flatten encRat).comp
      (fst (encList (encList encRat)) (encList encRat))).prod
      (snd (encList (encList encRat)) (encList encRat)))
  rw [show multiplier = rowDenomProd ∘ (fun x : Rational => x.1.flatten ++ x.2)
    from funext multiplier_flat]
  exact rowDenomProd_computableInPolyTime.comp h

theorem scaled_time :
    ComputableInPolyTime (fun p : ℕ × ℚ => Bound.scaled p.1 p.2)
      (encProd encNat encRat) encIntBin :=
  intBin_mul.comp ((rat_num.comp (snd encNat encRat)).prod
    (intBin_natCast.comp (binary_div' (fst encNat encRat) (rat_den.comp (snd encNat encRat)))))

theorem scaled_row_time :
    ComputableInPolyTime (fun p : ℕ × List ℚ => p.2.map (Bound.scaled p.1))
      (encProd encNat (encList encRat)) (encList encIntBin) :=
  mapWith scaled_time (fst encNat (encList encRat)) (snd encNat (encList encRat))

theorem clear_time : ComputableInPolyTime clear rationalEnc integerEnc :=
  (mapWith scaled_row_time multiplier_time
    (fst (encList (encList encRat)) (encList encRat))).prod
    (mapWith scaled_time multiplier_time (snd (encList (encList encRat)) (encList encRat)))

variable {I J : Type*} [Fintype I] [Fintype J]

theorem prod_order {l : List I} (nd : l.Nodup) (full : ∀ i, i ∈ l) (f : I → ℕ) :
    (l.map f).prod = ∏ i, f i := by
  classical
  have eq : l.toFinset = univ := eq_univ_of_forall (fun i => List.mem_toFinset.mpr (full i))
  rw [← List.prod_toFinset _ nd,eq]

theorem multiplier_eq (A : Matrix I J ℚ) (b : I → ℚ) (is : List I) (js : List J)
    (hi : is.Nodup) (hj : js.Nodup) (fi : ∀ i, i ∈ is) (fj : ∀ j, j ∈ js) :
    multiplier (is.map (fun i => js.map (A i)),is.map b) = Bound.multiplier A b := by
  simp only [multiplier,denominator,List.map_map,Function.comp_def,Bound.multiplier,
    Fintype.prod_sum_type,Fintype.prod_prod_type,Sum.elim_inl,Sum.elim_inr,
    prod_order hi fi,prod_order hj fj]

theorem clear_eq (A : Matrix I J ℚ) (b : I → ℚ) (is : List I) (js : List J)
    (hi : is.Nodup) (hj : js.Nodup) (fi : ∀ i, i ∈ is) (fj : ∀ j, j ∈ js) :
    clear (is.map (fun i => js.map (A i)),is.map b) =
      (is.map (fun i => js.map (Bound.integerMatrix A b i)),is.map (Bound.integerRhs A b)) := by
  simp only [clear,multiplier_eq A b is js hi hj fi fj,List.map_map,Function.comp_def,
    Bound.integerMatrix]
  rfl

end ATSP.Runtime.Tape
