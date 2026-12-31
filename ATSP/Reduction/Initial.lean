/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Shortcut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An initial path for the iteration in Appendix F.4

Between any two internal vertices the cheaper directed arc costs at
most the whole comparison path. Insert each new vertex just before the
first vertex to which that cheaper arc points. This orders consecutive
pairs correctly even when the comparison is nontransitive. The first
and last arcs also cost at most the comparison path by shortcutting.
-/

@[expose] public section
namespace ATSP.Reduction

open Cslib.Algorithms.Lean.TSP

variable {V : Type*} (c : DirectedMetric V)

def prefers (i j : V) := c.cost i j ≤ c.cost j i

def place (x : V) : List V → List V
  | [] => [x]
  | y::ys => if c.cost x y ≤ c.cost y x then x::y::ys else y::place x ys

def orient : List V → List V
  | [] => []
  | x::xs => place c x (orient xs)

theorem place_perm (x : V) (xs : List V) : (place c x xs).Perm (x::xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [place]
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (.swap x y ys)

theorem orient_perm (xs : List V) : (orient c xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (place_perm c x _).trans (ih.cons x)

private theorem place_chain (x : V) {xs : List V} (h : xs.IsChain (prefers c)) :
    (place c x xs).IsChain (prefers c) := by
  induction xs with
  | nil => exact List.isChain_singleton _
  | cons y ys ih =>
    rw [place]
    split
    next he => exact .cons_cons he h
    next he =>
      have hy : prefers c y x := (lt_of_not_ge he).le
      apply List.IsChain.cons (ih h.tail)
      cases ys with
      | nil => simpa [place] using hy
      | cons z zs =>
        have hz := (List.isChain_cons_cons.mp h).1
        rw [place]
        split
        · simpa using hy
        · simpa using hz

theorem orient_chain (xs : List V) : (orient c xs).IsChain (prefers c) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact place_chain c x ih

private theorem ordered_pair {x y : V} {xs : List V} (hne : x ≠ y)
    (hx : x ∈ xs) (hy : y ∈ xs) : [x,y].Sublist xs ∨ [y,x].Sublist xs := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    rcases List.mem_cons.mp hx with rfl|hxl
    · exact Or.inl (.cons_cons _ (List.singleton_sublist.mpr
        ((List.mem_cons.mp hy).resolve_left hne.symm)))
    rcases List.mem_cons.mp hy with rfl|hyl
    · exact Or.inr (.cons_cons _ (List.singleton_sublist.mpr hxl))
    exact (ih hxl hyl).imp (.cons z) (.cons z)

theorem bound_arc {s t x y : V} {xs : List V} (hx : x ∈ xs) (hy : y ∈ xs)
    (he : prefers c x y) : c.cost x y ≤ walkCost c.cost s xs t := by
  by_cases h : x = y
  · rw [h,c.diag]
    exact (c.nonneg s t).trans (shortcut_cost c (List.nil_sublist _) _ _)
  unfold prefers at he
  rcases ordered_pair h hx hy with hp|hp
  · have hh := shortcut_cost c hp s t
    simp only [walkCost] at hh
    linarith only [hh,c.nonneg s x,c.nonneg y t]
  · have hh := shortcut_cost c hp s t
    simp only [walkCost] at hh
    linarith only [hh,c.nonneg s y,c.nonneg x t,he]

private theorem chain_bound {xs : List V} {s t : V} {D : ℚ}
    (h : (s::xs ++ [t]).IsChain (fun i j => c.cost i j ≤ D)) :
    walkCost c.cost s xs t ≤ ((xs.length:ℚ)+1)*D := by
  induction xs generalizing s with
  | nil => simpa [walkCost] using (List.isChain_cons_cons.mp h).1
  | cons x xs ih =>
    have he := List.isChain_cons_cons.mp h
    rw [walkCost,List.length_cons,Nat.cast_succ]
    linarith only [ih he.2,he.1]

private theorem extend_chain {xs ys : List V} {s t : V}
    (h : xs.IsChain (prefers c)) (hm : ∀ i ∈ xs, i ∈ ys) :
    (s::xs ++ [t]).IsChain (fun i j => c.cost i j ≤ walkCost c.cost s ys t) := by
  let D := walkCost c.cost s ys t
  have link (i : V) (hi : i ∈ ys) : c.cost s i ≤ D ∧ c.cost i t ≤ D := by
    have le := shortcut_cost c (List.singleton_sublist.mpr hi) s t
    change c.cost s i + c.cost i t ≤ D at le
    constructor <;> linarith only [le,c.nonneg s i,c.nonneg i t]
  have aux {a : V} {l : List V} (hp : (a::l).IsChain (prefers c))
      (hs : ∀ i ∈ a::l, i ∈ ys) :
      ((a::l) ++ [t]).IsChain (fun i j => c.cost i j ≤ D) := by
    induction l generalizing a with
    | nil => exact .cons_cons (link a (hs a List.mem_cons_self)).2 (.singleton _)
    | cons b bs ih =>
      have h' := List.isChain_cons_cons.mp hp
      have hb : ∀ i ∈ b::bs, i ∈ ys := fun i hi => hs i (List.mem_cons_of_mem _ hi)
      exact .cons_cons (bound_arc c (hs _ List.mem_cons_self) (hb _ List.mem_cons_self) h'.1)
        (ih h'.2 hb)
  cases xs with
  | nil => exact .cons_cons (shortcut_cost c (List.nil_sublist _) _ _) (.singleton _)
  | cons a l => exact .cons_cons (link a (hm _ List.mem_cons_self)).1 (aux h hm)

variable [DecidableEq V]

def initial (s t : V) (enumeration : List V) := orient c (shortcut s t enumeration)

theorem initial_hamiltonian {s t : V} {xs : List V} (h : Spans s t xs) :
    Hamiltonian s t (initial c s t xs) := by
  obtain ⟨⟨hs,hn,ha,hb⟩,_⟩ := shortcut_spec c h
  have hp := orient_perm c (shortcut s t xs)
  exact ⟨fun i hi hj => hp.mem_iff.mpr (hs i hi hj),hp.nodup_iff.mpr hn,
    fun he => ha (hp.mem_iff.mp he),fun he => hb (hp.mem_iff.mp he)⟩

theorem initial_cost [Fintype V] {s t : V} (hd : s ≠ t) {xs ys : List V}
    (h : Spans s t xs) (hy : Spans s t ys) :
    walkCost c.cost s (initial c s t xs) t ≤
      ((Fintype.card V:ℚ)-1) * walkCost c.cost s ys t := by
  have hh := initial_hamiltonian c h
  have hm (i : V) (hi : i ∈ initial c s t xs) : i ∈ ys :=
    hy i (fun he => hh.2.2.1 (he ▸ hi)) (fun he => hh.2.2.2 (he ▸ hi))
  have hn : (s::t::initial c s t xs).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,hd,hh.2.2.1,hh.2.2.2,hh.2.1,false_or,not_false_eq_true,
      and_self]
  have hl : ((initial c s t xs).length:ℚ)+1 ≤ (Fintype.card V:ℚ)-1 := by
    have hv : (↑(s::t::initial c s t xs).length:ℚ) ≤ Fintype.card V := by
      exact_mod_cast hn.length_le_card
    simp only [List.length_cons,Nat.cast_succ] at hv
    linarith only [hv]
  exact (chain_bound c (extend_chain c (orient_chain _ _) hm)).trans
    (mul_le_mul_of_nonneg_right hl ((c.nonneg s t).trans (shortcut_cost c (List.nil_sublist _) _ _)))

end ATSP.Reduction
