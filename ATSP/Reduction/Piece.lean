/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Euler
public import ATSP.Reduction.Iteration
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Ordered path fragments for the tour-to-path reduction

A piece is a nonempty walk. A state retains the ordered pair of endpoints of
each piece. Different pieces may share a vertex in a replacement solution.
At the root, shortcutting removes additional visits.
-/

@[expose] public section
namespace ATSP.Reduction

open ATSP.Network Cslib.Algorithms.Lean.TSP

variable {V : Type*}

structure Piece (V : Type*) where
  start : V
  tail : List V
deriving DecidableEq

namespace Piece

def visits (p : Piece V) : List V := p.start :: p.tail
def stop (p : Piece V) : V := finish p.start p.tail
def ends (p : Piece V) := (p.start,p.stop)
def cost (c : DirectedMetric V) (p : Piece V) := charge c.cost p.start p.tail
def direct (e : V × V) : Piece V := ⟨e.1,[e.2]⟩
def prepend (x : V) (p : Piece V) : Piece V := ⟨x,p.visits⟩
def link (p q : Piece V) : Piece V := ⟨p.start,p.tail ++ q.visits⟩

theorem finish_app (s : V) (xs ys : List V) :
    finish s (xs ++ ys) = finish (finish s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem charge_app (c : DirectedMetric V) (s : V) (xs ys : List V) :
    charge c.cost s (xs ++ ys) = charge c.cost s xs + charge c.cost (finish s xs) ys := by
  induction xs generalizing s with
  | nil => simp [charge,finish]
  | cons i _ ih => simp only [List.cons_append,charge,finish,ih i,add_assoc]

theorem finish_last (s t : V) (l : List V) : finish s (l ++ [t]) = t := by
  rw [finish_app]
  rfl

theorem charge_last (c : DirectedMetric V) (s t : V) (l : List V) :
    charge c.cost s (l ++ [t]) = walkCost c.cost s l t := by
  induction l generalizing s with
  | nil => simp [walkCost,charge]
  | cons i _ ih => exact congrArg (c.cost s i + ·) (ih i)

theorem start_mem (p : Piece V) : p.start ∈ p.visits := List.mem_cons_self

theorem stop_mem (p : Piece V) : p.stop ∈ p.visits := by
  rcases p with ⟨s,t⟩
  induction t generalizing s with
  | nil => exact List.mem_cons_self
  | cons i _ ih => exact List.mem_cons_of_mem _ (ih i)

theorem ends_direct (e : V × V) : (direct e).ends = e := rfl

theorem cost_direct (c : DirectedMetric V) (e : V × V) :
    (direct e).cost c = c.cost e.1 e.2 := by simp [cost,direct,charge]

theorem visits_link (p q : Piece V) : (p.link q).visits = p.visits ++ q.visits := rfl

theorem stop_link (p q : Piece V) : (p.link q).stop = q.stop := by
  unfold link stop
  simp only [finish_app]
  rfl

theorem cost_link (c : DirectedMetric V) (p q : Piece V) :
    (p.link q).cost c = p.cost c + (c.cost p.stop q.start + q.cost c) := by
  unfold link cost
  simp only [charge_app]
  rfl

/-- Concatenate consecutive fragments with one direct arc at each gap. -/
def stitch (p : Piece V) : List (Piece V) → Piece V
  | [] => p
  | q::qs => p.link (stitch q qs)

theorem stitch_start (p : Piece V) (qs : List (Piece V)) :
    (p.stitch qs).start = p.start := by cases qs <;> rfl

end Piece

def trace (ps : List (Piece V)) : List V := ps.flatMap Piece.visits
def ports (ps : List (Piece V)) : List (V × V) := ps.map Piece.ends
def bill (c : DirectedMetric V) (ps : List (Piece V)) : ℚ := (ps.map (Piece.cost c)).sum

theorem trace_cons (p : Piece V) (ps : List (Piece V)) :
    trace (p::ps) = p.visits ++ trace ps := rfl

theorem ports_cons (p : Piece V) (ps : List (Piece V)) :
    ports (p::ps) = p.ends :: ports ps := rfl

theorem bill_cons (c : DirectedMetric V) (p : Piece V) (ps : List (Piece V)) :
    bill c (p::ps) = p.cost c + bill c ps := by simp [bill]

theorem bill_append (c : DirectedMetric V) (ps qs : List (Piece V)) :
    bill c (ps++qs) = bill c ps + bill c qs := by simp [bill]

theorem trace_append (ps qs : List (Piece V)) :
    trace (ps++qs) = trace ps ++ trace qs := by simp [trace]

theorem ports_append (ps qs : List (Piece V)) :
    ports (ps++qs) = ports ps ++ ports qs := by simp [ports]

theorem Piece.visits_stitch (p : Piece V) (ps : List (Piece V)) :
    (p.stitch ps).visits = trace (p::ps) := by
  induction ps generalizing p with
  | nil => simp [Piece.stitch,trace]
  | cons q qs ih => rw [Piece.stitch,Piece.visits_link,ih,trace_cons p]

def Covers (U : Finset V) (ps : List (Piece V)) : Prop := ∀ i ∈ U, i ∈ trace ps

def Within (U : Finset V) (ps : List (Piece V)) : Prop := ∀ i ∈ trace ps, i ∈ U

def width (ps : List (Piece V)) := ps.length

/-- At fixed endpoints, stitching adds the same charge after substitution. -/
theorem stitch_substitution (c : DirectedMetric V) {p q : Piece V} {ps qs : List (Piece V)}
    (h : ports (p::ps) = ports (q::qs)) :
    (p.stitch ps).ends = (q.stitch qs).ends ∧
    (p.stitch ps).cost c - bill c (p::ps) = (q.stitch qs).cost c - bill c (q::qs) := by
  induction ps generalizing p q qs with
  | nil =>
    cases qs with
    | nil =>
      simp only [ports_cons,List.cons.injEq] at h
      exact ⟨h.1,by simp [Piece.stitch,bill]⟩
    | cons => simp [ports] at h
  | cons a ps ih =>
    cases qs with
    | nil => simp [ports] at h
    | cons b qs =>
      rw [ports_cons p,ports_cons q,List.cons.injEq] at h
      obtain ⟨he,hc⟩ := ih h.2
      have ha := congrArg Prod.fst h.1
      have hb := congrArg Prod.snd h.1
      have hf := congrArg Prod.fst he
      have hg := congrArg Prod.snd he
      simp only [Piece.ends] at ha hb hf hg
      simp only [Piece.stitch]
      constructor
      · simp only [Piece.ends,Piece.stop_link]
        exact Prod.ext ha hg
      · rw [Piece.cost_link,Piece.cost_link,bill_cons,bill_cons c q,hb,hf]
        linarith only [hc]

end ATSP.Reduction
