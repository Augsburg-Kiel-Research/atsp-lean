/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerRelabel

/-! # Stitching first visits in order by shortest support walks -/

@[expose] public section
namespace ATSP.Runtime.EulerPaths
open Network Paths
variable {V A : Type*} [DecidableEq V] [DecidableEq A]

def first (l : List V) := l.reverse.dedup.reverse

def marks (R : Finset V) (l : List V) := (first l).filter (fun i => decide (i ∈ R))

private theorem dedup_last (l : List V) (i : V) :
    (l ++ [i]).dedup = (l.dedup.filter fun j => decide (j ≠ i)) ++ [i] := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.cons_append,List.dedup_cons,List.dedup_cons,ih]
    by_cases h : j = i
    · subst j
      by_cases k : i ∈ l <;> simp [k]
    · by_cases k : j ∈ l <;> simp [h,k]

theorem marks_cons (R : Finset V) (i : V) (l : List V) :
    marks R (i::l) = if i ∈ R then i :: marks (R.erase i) l else marks R l := by
  rw [marks,first,List.reverse_cons,dedup_last,List.reverse_append,List.reverse_singleton,
    List.singleton_append,List.filter_cons,← List.filter_reverse,List.filter_filter]
  by_cases h : i ∈ R
  · simp [marks,first,h,Finset.mem_erase,Bool.and_comm]
  · rw [ite_eq_right (by simpa using h),ite_eq_right h]
    apply List.filter_congr
    intro j _
    by_cases hj : j = i <;> simp [hj,h]

theorem marks_all (l : List V) [Fintype V] : marks Finset.univ l = first l := by
  simp [marks]

theorem first_map (f : V ↪ A) (l : List V) : first (l.map f) = (first l).map f := by
  simp only [first,← List.map_reverse,List.dedup_map_of_injective f.injective]

def connect (order : List A) (X : Matrix A) (region : List A) (C : Matrix A) (k : ℕ)
    (s t : A) :=
  (search order X region C s t k).getD []

def patch (order : List A) (X : Matrix A) (region : List A) (C : Matrix A) (k : ℕ)
    (s t : A) (trail : List A) :=
  (EulerStack.arcs s (first trail ++ [t])).flatMap fun p =>
    connect order X region C k p.1 p.2

def link (order : List A) (X : Matrix A) (region : List A) (C : Matrix A) (k : ℕ)
    (i j : A) (trail : List A) (s t : A) (host : Bool) :=
  let attach := connect order X region C k
  let l := if host then attach s i ++ (trail ++ attach j t) else attach s t
  patch order X region C k s t l

end ATSP.Runtime.EulerPaths
