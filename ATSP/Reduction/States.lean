/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Table
import Mathlib.Tactic.Ring

/-! # Enumerating the states using intervals of the known path -/

@[expose] public section
namespace ATSP.Reduction

variable {V : Type*}

def tuples (l : List V) : ℕ → List (List V)
  | 0 => [[]]
  | b+1 => [] :: l.flatMap (fun x => (tuples l b).map (x::·))

def slices (l : List V) :=
  (List.range (l.length+1)).flatMap (fun i =>
    (List.range (l.length+1)).map (fun j => (l.drop i).take j))

def pairs (l : List V) := l.flatMap (fun x => l.map (x,·))

theorem mem_tuples {l p : List V} {b : ℕ} : p ∈ tuples l b ↔ p.length ≤ b ∧ p ⊆ l := by
  induction b generalizing p with
  | zero => cases p <;> simp [tuples]
  | succ b ih =>
    cases p with
    | nil => simp [tuples]
    | cons x p =>
      simp only [tuples,List.mem_cons,List.mem_flatMap,List.mem_map,List.cons.injEq,ih,
        List.length_cons,Nat.succ_le_succ_iff,List.cons_subset]
      aesop

theorem mem_slices {l p : List V} (h : List.IsInfix p l) : p ∈ slices l := by
  obtain ⟨a,b,rfl⟩ := h
  refine List.mem_flatMap.mpr ⟨a.length,List.mem_range.mpr ?_,
    List.mem_map.mpr ⟨p.length,List.mem_range.mpr ?_,?_⟩⟩
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  · rw [List.append_assoc,List.drop_left,List.take_left]

theorem tuples_bound (l : List V) (b : ℕ) : (tuples l b).length ≤ (l.length+1)^b := by
  induction b with
  | zero => simp [tuples]
  | succ b ih =>
    rw [tuples,List.length_cons,List.length_flatMap,pow_succ',add_mul,one_mul]
    simp only [List.length_map,List.map_const',List.sum_replicate,smul_eq_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_pow _ _ (by omega))

theorem slices_length (l : List V) : (slices l).length = (l.length+1)^2 := by
  simp only [slices,List.length_flatMap,List.length_map,List.length_range,List.map_const',
    List.sum_replicate,smul_eq_mul,pow_two]

theorem pairs_length (l : List V) : (pairs l).length = l.length^2 := by
  simp only [pairs,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate,
    smul_eq_mul,pow_two]

variable [DecidableEq V]

def states (l : List V) (b : ℕ) : List (State V) :=
  (tuples (slices l) b).flatMap fun ls =>
    (tuples (pairs l) b).map (ls.flatten.toFinset,·)

theorem states_bound (l : List V) (b : ℕ) :
    (states l b).length ≤ ((l.length+1)^2+1)^b * (l.length^2+1)^b := by
  simp only [states,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate,
    smul_eq_mul]
  simpa only [slices_length,pairs_length] using
    Nat.mul_le_mul (tuples_bound (slices l) b) (tuples_bound (pairs l) b)

theorem states_width {l : List V} {b : ℕ} {k : State V} (h : k ∈ states l b) :
    k.2.length ≤ b := by
  obtain ⟨ls,_,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  exact (mem_tuples.mp hp).1

def Intervals (l : List V) (qs : List (Piece V)) : Prop :=
  ∀ q ∈ qs, List.IsInfix q.visits l

theorem mem_states {l : List V} {b : ℕ} {U : Finset V} {ps qs : List (Piece V)}
    (h : ∀ i, i ∈ l) (hp : ps.length ≤ b) (hq : qs.length ≤ b)
    (hi : Intervals l qs) (hw : Within U qs) (hc : Covers U qs) :
    (U,ports ps) ∈ states l b := by
  refine List.mem_flatMap.mpr ⟨qs.map Piece.visits,mem_tuples.mpr ⟨by simpa using hq,?_⟩,
    List.mem_map.mpr ⟨ports ps,mem_tuples.mpr ⟨by simpa [ports] using hp,?_⟩,?_⟩⟩
  · intro p hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    exact mem_slices (hi _ hq)
  · intro e _
    exact List.mem_flatMap.mpr ⟨e.1,h _,List.mem_map.mpr ⟨e.2,h _,rfl⟩⟩
  · refine Prod.ext ?_ rfl
    change (trace qs).toFinset = U
    ext i
    rw [List.mem_toFinset]
    exact ⟨hw _,hc _⟩

end ATSP.Reduction
