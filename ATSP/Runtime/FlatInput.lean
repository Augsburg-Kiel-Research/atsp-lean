/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.MetricTape
public import ATSP.Runtime.OptimizeTariff
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

/-! # From a numbered metric to a flat rational table

Forgetting the vertex bounds and the metric laws preserves the data
bits. The matrix length bounds the dimension, and the dimension bounds
the endpoints. These three bounds justify binary to unary conversion
without assuming a unary input. Costs stay in their binary encoding.
-/

set_option synthInstance.maxSize 4096
@[expose] public section
namespace ATSP.Runtime.Flat
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Instance := (ℕ × ℕ × ℕ) × List ℚ

def instanceEnc : Instance ↪ List Bool :=
  encProd (encProd encUnary (encProd encUnary encUnary)) (encList encRat)

variable {n : ℕ}

def flat (c : DirectedMetric (Fin n)) (s t : Fin n) : Instance :=
  ((n,s.val,t.val),MetricTape.entries c)

private def binary (z : (n : ℕ) × (Fin n × Fin n) × DirectedMetric (Fin n)) :=
  (z.1,(z.2.1.1.val,z.2.1.2.val),MetricTape.entries z.2.2)

private theorem binary_time :
    ComputableInPolyTime binary MetricTape.encInstance
      (encProd encNat (encProd (encProd encNat encNat) (encList encRat))) :=
  of_eq fun _ => rfl

theorem flat_time :
    ComputableInPolyTime (fun z => flat z.2.2 z.2.1.1 z.2.1.2)
      MetricTape.encInstance instanceEnc := by
  have h := binary_time
  have rows := h.snd'.snd'
  have hn := binary_to_unary_bounded h.fst' ((length_list encRat).comp rows) (by
    rintro ⟨n,⟨s,t⟩,c⟩
    change n ≤ (MetricTape.entries c).length
    rw [MetricTape.entries_length]
    exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt s.isLt))
  have hs := binary_to_unary_bounded h.snd'.fst'.fst' hn (fun z => z.2.1.1.isLt.le)
  have ht := binary_to_unary_bounded h.snd'.fst'.snd' hn (fun z => z.2.1.2.isLt.le)
  exact (hn.prod (hs.prod ht)).prod rows

/-- Equal endpoints select the anchored tour case. -/
def equal (x : Instance) : Bool := decide (x.1.2.1 = x.1.2.2)

theorem equal_time : ComputableInPolyTime equal instanceEnc encBool := by
  have z := id' (encIn := instanceEnc)
  exact z.fst'.snd'.fst'.decide_eq' z.fst'.snd'.snd'

theorem equal_flat (c : DirectedMetric (Fin n)) (s t : Fin n) :
    equal (flat c s t) = true ↔ s = t := by
  change decide (s.val = t.val) = true ↔ s = t
  exact ⟨fun h => Fin.ext (of_decide_eq_true h),fun h => decide_eq_true (congrArg Fin.val h)⟩

def entry (q : ℚ) : ℕ := max q.num.natAbs.size q.den.size

def width (l : List ℚ) : ℕ := (l.map entry).foldl max 0

theorem entry_time : ComputableInPolyTime entry encRat encUnary :=
  unary_max' (binary_size.comp (intBin_natAbs.comp rat_num)) (binary_size.comp rat_den)

theorem width_time : ComputableInPolyTime width (encList encRat) encUnary :=
  (unary_foldl_max 0).comp (ComputableInPolyTime.map entry_time)

private theorem fold_le (l : List ℚ) (a b : ℕ) :
    (l.map entry).foldl max a ≤ b ↔ a ≤ b ∧ ∀ x ∈ l, entry x ≤ b := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.foldl_cons,ih,max_le_iff,
      List.forall_mem_cons,and_assoc]

theorem width_le {l : List ℚ} {b : ℕ} : width l ≤ b ↔ ∀ x ∈ l, entry x ≤ b := by
  rw [width,fold_le]
  exact and_iff_right (Nat.zero_le _)

theorem width_length (l : List ℚ) : width l ≤ (encList encRat l).length := by
  refine width_le.mpr fun x hx => ?_
  have h := length_le_encList_of_mem encRat hx
  exact max_le ((Nat.size_le.mpr (natAbs_num_lt_two_pow_length_encRat x)).trans h)
    ((Nat.size_le.mpr (den_lt_two_pow_length_encRat x)).trans h)

theorem width_eq (c : DirectedMetric (Fin n)) :
    width (MetricTape.entries c) = Optimize.width (Prices.arcCost c) := by
  apply Nat.le_antisymm
  · apply width_le.mpr
    intro q hq
    obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp hq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    exact Finset.le_sup (f := fun e => entry (Prices.arcCost c e)) (Finset.mem_univ (i,j))
  · apply Finset.sup_le
    rintro ⟨i,j⟩ _
    exact (width_le.mp (le_refl (width (MetricTape.entries c)))) (c.cost i j)
      (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩)

theorem width_input (c : DirectedMetric (Fin n)) (s t : Fin n) :
    Optimize.width (Prices.arcCost c) ≤ (MetricTape.input c s t).length := by
  rw [← width_eq]
  exact (width_length _).trans ((MetricTape.block_le c).trans (MetricTape.metric_le_input c s t))

theorem input_width_time :
    ComputableInPolyTime (fun z => Optimize.width (Prices.arcCost z.2.2))
      MetricTape.encInstance encUnary := by
  apply (width_time.comp flat_time.snd').of_enc_eq
  intro z
  simp only [Function.comp_apply,flat,width_eq]

end ATSP.Runtime.Flat
