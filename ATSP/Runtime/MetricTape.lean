/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompactBits
public import ATSP.Runtime.Back
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.List.RowMajorFinRange
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.GCongr

/-! # Binary input and output for directed metrics

The dimension precedes a pair of endpoints and all entries of the
cost matrix in row-major order. Equal endpoints denote an anchored
tour. As in `Hamiltonian`, only the internal vertices are returned.
The embeddings include the dimension, so injectivity holds across
different vertex counts as well.
-/

@[expose] public section
namespace ATSP.Runtime.MetricTape
open Cslib.Encoding Turing.MultiTapeTM
open ATSP.Runtime.Compact (Bits)

variable {n : ℕ} (c : DirectedMetric (Fin n)) (s t : Fin n)

def entries : List ℚ :=
  (List.finRange n).flatMap fun i => (List.finRange n).map (c.cost i)

theorem entries_length : (entries c).length = n*n := List.length_flatMap_finRange c.cost

theorem read (i j : Fin n) : (entries c)[i.val * n + j.val]? = some (c.cost i j) := by
  have h : i.val * n + j.val < (entries c).length := by
    rw [entries_length]
    exact List.mul_add_lt_sq i.isLt j.isLt
  rw [List.getElem?_eq_getElem h]
  exact congrArg some (List.getElem_flatMap_finRange c.cost i j h)

theorem entries_injective : Function.Injective (entries (n := n)) := by
  intro c d h
  have he : c.cost = d.cost := by
    funext i j
    apply Option.some.inj
    rw [← read,← read,h]
  cases c
  cases d
  cases he
  rfl

def block (n : ℕ) : DirectedMetric (Fin n) ↪ List Bool :=
  ⟨fun c => encList encRat (entries c),(encList encRat).injective.comp entries_injective⟩

def vertex (n : ℕ) : Fin n ↪ List Bool :=
  ⟨fun i => encNat i.val,encNat.injective.comp Fin.val_injective⟩

def encMetric : ((n : ℕ) × DirectedMetric (Fin n)) ↪ List Bool :=
  encSigma encNat block

def encInstance : ((n : ℕ) × (Fin n × Fin n) × DirectedMetric (Fin n)) ↪ List Bool :=
  encSigma encNat fun n => encProd (encProd (vertex n) (vertex n)) (block n)

def metric := encMetric ⟨n,c⟩
def input := encInstance ⟨n,(s,t),c⟩
def tour (r : Fin n) := input c r r
def path := input c s t

/-- For a fixed approximation parameter, `path` already contains all
instance data. If the parameter itself is part of the input, prefix
the same data with the framed rational parameter. -/
def encPath := encProd encRat encInstance

def pathWith (ε : ℚ) := encPath (ε,⟨n,(s,t),c⟩)

theorem pathWith_length (ε : ℚ) :
    (pathWith c s t ε).length = 2 * (encRat ε).length + 1 + (path c s t).length := by
  rw [pathWith,encPath,length_encProd]
  rfl

theorem path_le_pathWith (ε : ℚ) : (path c s t).length ≤ (pathWith c s t ε).length := by
  rw [pathWith_length]
  exact Nat.le_add_left _ _

theorem parameter_bits (ε : ℚ) : Bits ε (pathWith c s t ε).length :=
  Bits.mono ⟨(natAbs_num_lt_two_pow_length_encRat ε).le,(den_lt_two_pow_length_encRat ε).le⟩
    (by rw [pathWith_length]; omega)

theorem metric_injective : Function.Injective (metric (n := n)) := by
  intro c d h
  exact eq_of_heq (Sigma.mk.inj (encMetric.injective h)).2

theorem input_injective {c d : DirectedMetric (Fin n)} {s t u v : Fin n}
    (h : input c s t = input d u v) : c = d ∧ s = u ∧ t = v := by
  have he : ((s,t),c) = ((u,v),d) := eq_of_heq (Sigma.mk.inj (encInstance.injective h)).2
  exact ⟨congrArg Prod.snd he,congrArg (fun z => z.1.1) he,congrArg (fun z => z.1.2) he⟩

/-- Restrict the joint input encoding to the diagonal pair of endpoints. -/
def encTour : ((n : ℕ) × Fin n × DirectedMetric (Fin n)) ↪ List Bool where
  toFun x := tour x.2.2 x.2.1
  inj' x y h := by
    let drop : ((n : ℕ) × (Fin n × Fin n) × DirectedMetric (Fin n)) →
        ((n : ℕ) × Fin n × DirectedMetric (Fin n)) := fun z => ⟨z.1,z.2.1.1,z.2.2⟩
    have he : (⟨x.1,(x.2.1,x.2.1),x.2.2⟩ : (n : ℕ) × (Fin n × Fin n) × DirectedMetric (Fin n)) =
        ⟨y.1,(y.2.1,y.2.1),y.2.2⟩ := encInstance.injective h
    exact congrArg drop he

theorem metric_length :
    (metric c).length = 2 * (encNat n).length + 1 + (encList encRat (entries c)).length := by
  rw [metric,encMetric,length_encSigma]
  rfl

theorem input_length :
    (input c s t).length = 2 * (encNat n).length + 1 +
      (2 * (2 * (encNat s.val).length + 1 + (encNat t.val).length) + 1 +
        (encList encRat (entries c)).length) := by
  rw [input,encInstance,length_encSigma]
  simp only [length_encProd]
  rfl

theorem metric_le_input : (metric c).length ≤ (input c s t).length := by
  rw [metric_length,input_length]
  omega

theorem block_le : (encList encRat (entries c)).length ≤ (metric c).length := by
  rw [metric_length]
  exact Nat.le_add_left _ _

/-- Each rational has at least four bits and the list framing uses
two bits per payload bit plus a delimiter. -/
theorem square_le : n*n*9 ≤ (metric c).length := by
  apply le_trans _ (block_le c)
  rw [Turing.MultiTapeTM.length_encList]
  have h : ∀ a ∈ entries c, 9 ≤ 2 * (encRat a).length + 1 := fun a _ =>
    Nat.succ_le_succ (Nat.mul_le_mul_left 2 (four_le_length_encRat a))
  have hh := List.sum_le_sum (f := fun _ => 9) h
  rw [List.map_const',List.sum_replicate,smul_eq_mul,entries_length] at hh
  exact hh

private theorem linear (n : ℕ) : n ≤ n*n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)

theorem dimension_le : n ≤ (metric c).length := by
  have := linear n
  have := square_le c
  omega

theorem size : n ≤ (input c s t).length := (dimension_le c).trans (metric_le_input c s t)

theorem capacity_le : Capacity.cap n ≤ (input c s t).length := by
  apply le_trans _ (metric_le_input c s t)
  unfold Capacity.cap
  have := linear n
  have := square_le c
  omega

theorem entry_length (i j : Fin n) : (encRat (c.cost i j)).length ≤ (metric c).length := by
  have hm : c.cost i j ∈ entries c := List.mem_flatMap.mpr
    ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩
  have he := List.le_sum_of_mem (List.mem_map_of_mem (f := fun q => (encRat q).length) hm)
  exact he.trans ((sum_length_le_length_encList encRat _).trans (block_le c))

theorem metric_bits (i j : Fin n) : Bits (c.cost i j) (metric c).length :=
  Bits.mono ⟨(natAbs_num_lt_two_pow_length_encRat _).le,
    (den_lt_two_pow_length_encRat _).le⟩ (entry_length c i j)

theorem cost_bits (i j : Fin n) : Bits (c.cost i j) (input c s t).length :=
  (metric_bits c i j).mono (metric_le_input c s t)

theorem cap_bits : Bits (Capacity.cap n : ℚ) (input c s t).length := by
  rw [Bits,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
  exact ⟨(capacity_le c s t).trans Nat.lt_two_pow_self.le,Nat.one_le_pow _ 2 (by decide)⟩

def rationalBound (k : ℕ) := 2 * (k+1) + (k+1) + 3

def inputBound (n k : ℕ) :=
  2*n + 1 + (2 * (2*n + 1 + n) + 1 + n*n * (2 * rationalBound k + 1))

/-- The converse comparison only requires a bound on the individual
costs. There is no common-denominator assumption. -/
theorem input_bound {k : ℕ} (hc : ∀ i j, Bits (c.cost i j) k) :
    (input c s t).length ≤ inputBound n k := by
  have hw : ((2:ℕ)^k).size ≤ k+1 :=
    Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hh := length_encList_le encRat (entries c) (b := rationalBound k) (by
    intro q hq
    obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp hq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    refine (length_encRat_le _ (hc i j).1 (hc i j).2).trans ?_
    unfold rationalBound
    gcongr)
  rw [entries_length] at hh
  have hn : (encNat n).length ≤ n :=
    length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self
  have hs : (encNat s.val).length ≤ n :=
    length_encNat_le_of_lt_two_pow (s.isLt.trans Nat.lt_two_pow_self)
  have ht : (encNat t.val).length ≤ n :=
    length_encNat_le_of_lt_two_pow (t.isLt.trans Nat.lt_two_pow_self)
  rw [input_length,inputBound]
  omega

def Fits (p : Compact.Input (Fin n)) (k : ℕ) : Prop :=
  (∀ i j, Bits (p.matrix i j) k) ∧ (∀ i, Bits (p.rhs i) k) ∧
  (∀ j, Bits (Compact.objective c j) k) ∧ Bits (Capacity.cap n : ℚ) k

theorem tour_lp (r : Fin n) : Fits c (Compact.tour r) (tour c r).length :=
  ⟨fun i j => (Compact.matrix_bits _ i j).mono (Nat.zero_le _),
   fun i => (Compact.tour_bits _ i).mono (Nat.zero_le _),
   Compact.objective_bits c (cost_bits c r r),cap_bits c r r⟩

theorem path_lp : Fits c (Compact.path s t) (path c s t).length :=
  ⟨fun i j => (Compact.matrix_bits _ i j).mono (Nat.zero_le _),
   fun i => (Compact.path_bits _ _ i).mono (Nat.zero_le _),
   Compact.objective_bits c (cost_bits c s t),cap_bits c s t⟩

theorem pathWith_lp (ε : ℚ) : Fits c (Compact.path s t) (pathWith c s t ε).length := by
  obtain ⟨hm,hb,ho,hc⟩ := path_lp c s t
  have he := path_le_pathWith c s t ε
  exact ⟨fun i j => (hm i j).mono he,fun i => (hb i).mono he,fun j => (ho j).mono he,hc.mono he⟩

def answer (xs : List (Fin n)) := encList encNat (xs.map Fin.val)

theorem answer_injective : Function.Injective (answer (n := n)) :=
  (encList encNat).injective.comp (List.map_injective_iff.mpr Fin.val_injective)

def encAnswer (n : ℕ) : List (Fin n) ↪ List Bool := ⟨answer,answer_injective⟩

variable {s t} {xs : List (Fin n)}

theorem answer_bound (h : Hamiltonian s t xs) :
    (answer xs).length ≤ n * (2 * (n.log2 + 1) + 1) := by
  have hh := length_encList_le encNat (xs.map Fin.val) (b := n.log2+1) (by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact length_encNat_le_log2 i.isLt.le)
  rw [List.length_map] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (h.2.1.length_le_card.trans_eq (Fintype.card_fin n)))

theorem answer_le_input (h : Hamiltonian s t xs) :
    (answer xs).length ≤ (input c s t).length := by
  have hh := length_encList_le encNat (xs.map Fin.val) (b := n) (by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact length_encNat_le_of_lt_two_pow (i.isLt.trans Nat.lt_two_pow_self))
  rw [List.length_map] at hh
  apply le_trans (hh.trans (Nat.mul_le_mul_right _
    (h.2.1.length_le_card.trans_eq (Fintype.card_fin n))))
  apply le_trans _ (metric_le_input c s t)
  rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm n 2,Nat.mul_assoc]
  have := square_le c
  have := linear n
  omega

theorem answer_le_pathWith (ε : ℚ) (h : Hamiltonian s t xs) :
    (answer xs).length ≤ (pathWith c s t ε).length :=
  (answer_le_input c h).trans (path_le_pathWith c s t ε)

end ATSP.Runtime.MetricTape
