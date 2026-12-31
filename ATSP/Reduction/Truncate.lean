/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Geometry

/-! # Capping the state width using the number of vertices -/

@[expose] public section
namespace ATSP.Reduction

def powCut (n k : ℕ) := min n (2^(min n k))

theorem powCut_eq (n k : ℕ) : powCut n k = min n (2^k) := by
  by_cases h : k ≤ n
  · rw [powCut,min_eq_right h]
  · have hh := le_of_not_ge h
    rw [powCut,min_eq_left hh,min_eq_left Nat.lt_two_pow_self.le,
      min_eq_left (hh.trans Nat.lt_two_pow_self.le)]

/-- Neither exponentiation allocates more than n+1 binary digits. -/
def limited (A n : ℕ) := min n ((1+4*A)*powCut n (powCut n (16*A)))

theorem limited_eq (A n : ℕ) : limited A n = min n (cap A) := by
  rw [limited,cap,threshold,powCut_eq n (16*A)]
  rw [powCut,← min_assoc,min_self]
  rw [show min n (2^(min n (2^(16*A)))) = min n (2^(2^(16*A))) from powCut_eq _ _]
  by_cases h : n ≤ 2^(2^(16*A))
  · have hp : 0 < 1+4*A := by omega
    rw [min_eq_left h,min_eq_left (Nat.le_mul_of_pos_left _ hp),
      min_eq_left (h.trans (Nat.le_mul_of_pos_left _ hp))]
  · rw [min_eq_right (le_of_not_ge h)]

variable {V : Type*}

theorem length_le_trace (ps : List (Piece V)) : ps.length ≤ (trace ps).length := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    rw [trace_cons,List.length_append,Piece.visits,List.length_cons,List.length_cons]
    omega

variable [DecidableEq V] {c : DirectedMetric V} {l : List V} {U : Finset V}
    {ps : List (Piece V)} {n b : ℕ}

theorem mem_states_large (hl : ∀ i, i ∈ l) (hn : l.length ≤ n)
    (hp : (trace ps).length ≤ n) : (U,ports ps) ∈ states l n := by
  let qs := (l.filter (· ∈ U)).map single
  have hh : trace qs = l.filter (· ∈ U) := by
    unfold qs
    induction l.filter (· ∈ U) with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,trace_cons,ih]; rfl
  apply mem_states (qs := qs) hl ((length_le_trace _).trans hp)
  · unfold qs
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans hn
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    obtain ⟨a,d,he⟩ := List.append_of_mem (List.mem_filter.mp hi).1
    exact ⟨a,d,by simpa [single,Piece.visits] using he.symm⟩
  · intro i hi
    rw [hh,List.mem_filter] at hi
    exact of_decide_eq_true hi.2
  · intro i hi
    rw [hh,List.mem_filter]
    exact ⟨hl i,decide_eq_true hi⟩

theorem Decomp.restrict_width {w : ℚ} (tree : Decomp c (states l b) U ps w)
    (hl : ∀ i, i ∈ l) (hn : l.length ≤ n) (hp : (trace ps).length ≤ n) :
    Decomp c (states l (min n b)) U ps w := by
  by_cases h : b ≤ n
  · rw [min_eq_right h]; exact tree
  rw [min_eq_left (le_of_not_ge h)]
  induction tree with
  | leaf _ hw hc hd => exact .leaf (mem_states_large hl hn hp) hw hc hd
  | fork _ hu ltA ltB split _ _ ihA ihB =>
    have hh := split.trace_perm.length_eq
    rw [List.length_append] at hh
    exact .fork (mem_states_large hl hn hp) hu ltA ltB split (ihA (by omega)) (ihB (by omega))

variable [Fintype V]

theorem Decomposes.truncate {A : ℕ} {s t : V} {α δ : ℚ}
    (h : Decomposes c (cap A) s t α δ) :
    Decomposes c (limited A (Fintype.card V+2)) s t α δ := by
  rw [limited_eq]
  intro xs hx ys hy
  obtain ⟨w,tree,hw⟩ := h xs hx ys hy
  refine ⟨w,tree.restrict_width (mem_full hx.1) ?_ ?_,hw⟩
  · simp only [full,Piece.visits,List.length_cons,List.length_append,List.length_nil]
    have := hx.2.1.length_le_card
    omega
  · simp only [trace,full,Piece.visits,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_cons,List.length_append,List.length_nil]
    have := hy.2.1.length_le_card
    omega

end ATSP.Reduction
