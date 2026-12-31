/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Arcs

/-! # Charging the number of runs in a slab to upward crossings -/

@[expose] public section
namespace ATSP.Reduction

variable {V : Type*}

def jumps (f : V → ℕ) (k : ℕ) (e : V × V) := f e.1 < k ∧ k ≤ f e.2

instance (f : V → ℕ) (k : ℕ) (e : V × V) : Decidable (jumps f k e) := by
  unfold jumps
  infer_instance

def hits (f : V → ℕ) (k : ℕ) (es : List (V × V)) :=
  (es.map (fun e => if jumps f k e then 1 else 0)).sum

theorem hits_cons (f : V → ℕ) (k : ℕ) (e : V × V) (es : List (V × V)) :
    hits f k (e::es) = (if jumps f k e then 1 else 0) + hits f k es := by simp [hits]

theorem hits_append (f : V → ℕ) (k : ℕ) (xs ys : List (V × V)) :
    hits f k (xs++ys) = hits f k xs + hits f k ys := by simp [hits]

def slab (U : Finset V) (f : V → ℕ) (l h : ℕ) :=
  U.filter (fun x => l ≤ f x ∧ f x < h)

variable [DecidableEq V] {U : Finset V} {f : V → ℕ} {l h : ℕ}

omit [DecidableEq V] in
theorem mem_slab {x : V} : x ∈ slab U f l h ↔ x ∈ U ∧ l ≤ f x ∧ f x < h :=
  Finset.mem_filter

theorem runs_bound {x : V} {xs : List V} (hu : ∀ i ∈ x::xs, i ∈ U) :
    (runs (slab U f l h) x xs).length ≤ (if l ≤ f x then 1 else 0) +
      hits f l (route x xs) + hits f h (route x xs) := by
  induction xs generalizing x with
  | nil =>
    by_cases hx : x ∈ slab U f l h
    · simp [runs,hx,(mem_slab.mp hx).2.1,hits,route]
    · simp [runs,hx]
  | cons y ys ih =>
    rw [List.forall_mem_cons] at hu
    have hh := ih hu.2
    rw [runs,route,hits_cons,hits_cons]
    dsimp only
    by_cases hx : x ∈ slab U f l h
    · rw [ite_eq_left hx]
      have hxl := (mem_slab.mp hx).2
      by_cases hy : y ∈ slab U f l h
      · obtain ⟨p,ps,hp,_⟩ := runs_head hy ys
        rw [ite_eq_left hy,hp,attach,List.length_cons,ite_eq_left hxl.1]
        rw [hp,List.length_cons] at hh
        split at hh <;> omega
      · rw [ite_eq_right hy,List.length_cons,ite_eq_left hxl.1]
        by_cases yl : l ≤ f y
        · have jy : jumps f h (x,y) :=
            ⟨hxl.2,le_of_not_gt fun yh => hy (mem_slab.mpr ⟨hu.2 y List.mem_cons_self,yl,yh⟩)⟩
          rw [ite_eq_left jy]
          rw [ite_eq_left yl] at hh
          omega
        · rw [ite_eq_right yl] at hh
          omega
    · rw [ite_eq_right hx]
      by_cases yl : l ≤ f y
      · rw [ite_eq_left yl] at hh
        by_cases xl : l ≤ f x
        · rw [ite_eq_left xl]; omega
        · rw [ite_eq_left (show jumps f l (x,y) from ⟨lt_of_not_ge xl,yl⟩)]
          omega
      · rw [ite_eq_right yl] at hh
        omega

theorem slab_bound {ps : List (Piece V)} (hu : Within U ps) :
    (cut (slab U f l h) ps).length ≤ ps.length + hits f l (arcs ps) + hits f h (arcs ps) := by
  induction ps with
  | nil => simp [cut]
  | cons p ps ih =>
    have hh := runs_bound (f := f) (l := l) (h := h) (x := p.start) (xs := p.tail)
      (fun i hi => hu i (List.mem_append_left _ hi))
    have ht := ih hu.tail
    rw [cut_cons,List.length_append,arcs_cons,hits_append,hits_append,List.length_cons]
    split at hh <;> omega

end ATSP.Reduction
