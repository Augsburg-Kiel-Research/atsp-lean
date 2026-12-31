/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Bisect
import Mathlib.Tactic.Linarith

/-! # Arc lists with multiplicities and arbitrary nonnegative charges -/

@[expose] public section
namespace ATSP.Reduction
open ATSP.Network

variable {V : Type*}

def route (x : V) : List V → List (V × V)
  | [] => []
  | y::ys => (x,y) :: route y ys

def arcs (ps : List (Piece V)) := ps.flatMap (fun p => route p.start p.tail)

def toll (g : V × V → ℚ) (es : List (V × V)) := (es.map g).sum

theorem toll_cons (g : V × V → ℚ) (e : V × V) (es : List (V × V)) :
    toll g (e::es) = g e + toll g es := by simp [toll]

theorem toll_append (g : V × V → ℚ) (xs ys : List (V × V)) :
    toll g (xs++ys) = toll g xs + toll g ys := by simp [toll]

theorem route_link (p q : Piece V) : route (p.link q).start (p.link q).tail =
    route p.start p.tail ++ (p.stop,q.start) :: route q.start q.tail := by
  rcases p with ⟨x,xs⟩
  simp only [Piece.link,Piece.stop]
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [List.cons_append,route,finish,ih]

theorem arcs_cons (p : Piece V) (ps : List (Piece V)) :
    arcs (p::ps) = route p.start p.tail ++ arcs ps := rfl

theorem arcs_append (ps qs : List (Piece V)) :
    arcs (ps++qs) = arcs ps ++ arcs qs := by simp [arcs]

theorem bill_toll (c : DirectedMetric V) (ps : List (Piece V)) :
    bill c ps = toll (fun e => c.cost e.1 e.2) (arcs ps) := by
  have hh (x : V) (xs : List V) :
      charge c.cost x xs = toll (fun e => c.cost e.1 e.2) (route x xs) := by
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih => rw [charge,route,toll_cons,ih]
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [bill_cons,arcs_cons,toll_append,ih,Piece.cost,hh]

theorem ends_mem {ps : List (Piece V)} {e : V × V} (he : e ∈ arcs ps) :
    e.1 ∈ trace ps ∧ e.2 ∈ trace ps := by
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp he
  suffices e.1 ∈ p.visits ∧ e.2 ∈ p.visits from
    ⟨List.mem_flatMap.mpr ⟨_,hp,this.1⟩,List.mem_flatMap.mpr ⟨_,hp,this.2⟩⟩
  clear hp
  rcases p with ⟨x,xs⟩
  change e ∈ route x xs at hm
  change e.1 ∈ x::xs ∧ e.2 ∈ x::xs
  induction xs generalizing x with
  | nil => simp [route] at hm
  | cons y ys ih =>
    rw [route,List.mem_cons] at hm
    rcases hm with rfl|hm
    · simp
    · exact ⟨List.mem_cons_of_mem _ (ih y hm).1,List.mem_cons_of_mem _ (ih y hm).2⟩

theorem Join.toll_le {ps qs : List (Piece V)} {g : V × V → ℚ}
    (h : Join ps qs) (hg : ∀ e, 0 ≤ g e) : toll g (arcs ps) ≤ toll g (arcs qs) := by
  induction h with
  | nil => exact le_rfl
  | keep p _ ih =>
    rw [arcs_cons,arcs_cons p,toll_append,toll_append]
    exact add_le_add_right ih _
  | @fuse p ps q qs _ ih =>
    rw [arcs_cons,arcs_cons (p.link q),route_link,toll_append,toll_append,toll_append,toll_cons]
    rw [arcs_cons,toll_append] at ih
    linarith only [ih,hg (p.stop,q.start)]

theorem Split.toll_le {ps xs ys : List (Piece V)} {g : V × V → ℚ}
    (h : Split ps xs ys) (hg : ∀ e, 0 ≤ g e) :
    toll g (arcs xs) + toll g (arcs ys) ≤ toll g (arcs ps) := by
  obtain ⟨zs,hz,hj⟩ := h
  have he : (arcs zs).Perm (arcs (xs++ys)) := hz.flatMap (fun _ _ => List.Perm.refl _)
  rw [← toll_append,← arcs_append,show toll g (arcs (xs++ys)) = toll g (arcs zs) from
    (he.symm.map g).sum_eq]
  exact hj.toll_le hg

end ATSP.Reduction
