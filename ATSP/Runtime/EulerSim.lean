/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerStack
public import ATSP.Network.Euler
import Mathlib.Data.List.Count

/-!
# Exact simulation of the directed Euler algorithm

The stack can carry arbitrary injective names for the vertices. The relation
to rational arc multiplicities only refers to the current list of unused
copies. The induction permits an arbitrary pending stack and output suffix,
which is essential when the second child uses the first child's residual.
-/

@[expose] public section
namespace ATSP.Runtime.EulerStack
open Network

variable {V A : Type*} [DecidableEq A] {f : V ↪ A} {x : Amount V}
    {es : List (A × A)}

def Represents (f : V ↪ A) (x : Amount V) (es : List (A × A)) : Prop :=
  ∀ e : V × V, x e = (es.count (f e.1,f e.2) : ℚ)

theorem Represents.mem (h : Represents f x es) (s v : V) :
    (f s,f v) ∈ es ↔ 1 ≤ x (s,v) := by
  rw [h (s,v),← List.one_le_count_iff]
  exact_mod_cast Iff.rfl

theorem Represents.next_eq (h : Represents f x es) (order : List V) (s : V) :
    next (order.map f) (f s) es =
      (order.find? fun v => decide (1 ≤ x (s,v))).map f := by
  rw [next,List.find?_map]
  simp only [Function.comp_def,h.mem]

variable [DecidableEq V]

theorem Represents.erase (h : Represents f x es) {s v : V} (he : (f s,f v) ∈ es) :
    Represents f (eraseArc x s v) (es.erase (f s,f v)) := by
  intro e
  by_cases hh : e = (s,v)
  · subst e
    have hu := List.one_le_count_iff.mpr he
    simp [eraseArc,h (s,v),Nat.cast_sub hu]
  · have ne : (f e.1,f e.2) ≠ (f s,f v) := by
      intro eq
      exact hh (Prod.ext (f.injective (congrArg Prod.fst eq))
        (f.injective (congrArg Prod.snd eq)))
    simp only [eraseArc,Pi.sub_apply,Pi.single_eq_of_ne hh,sub_zero,h e,
      List.count_erase_of_ne ne]

theorem simulate (order : List V) (n : ℕ) (s : V)
    (h : Represents f x es) (st : List (ℕ × A)) (ys : List A) :
    ∃ rest, Represents f (trace order n s x).2 rest ∧
      rest.length + (trace order n s x).1.length = es.length ∧
      loop (order.map f) (traceCalls order n s x) ((n,f s)::st,ys,es) =
        (st,f s :: ((trace order n s x).1.map f ++ ys),rest) := by
  induction n generalizing s x es st ys with
  | zero => exact ⟨es,h,rfl,rfl⟩
  | succ n ih =>
    rw [trace,traceCalls]
    cases he : order.find? (fun v => decide (1 ≤ x (s,v))) with
    | none =>
      refine ⟨es,h,rfl,?_⟩
      simp only [loop,step,h.next_eq,he,Option.map_none,List.map_nil,List.nil_append]
    | some v =>
      have hm := (h.mem s v).mpr (by simpa using List.find?_some he)
      obtain ⟨a,ha,la,ea⟩ := ih v (h.erase hm) ((n,f s)::st) ys
      obtain ⟨b,hb,lb,eb⟩ := ih s ha st
        (f v :: ((trace order n v (eraseArc x s v)).1.map f ++ ys))
      refine ⟨b,hb,?_,?_⟩
      · have hp := List.length_pos_of_mem hm
        rw [List.length_erase_of_mem hm] at la
        simp only [List.length_append,List.length_cons]
        omega
      · dsimp only
        rw [loop_add,loop_add,loop,loop,step,h.next_eq,he]
        simp only [Option.map_some,ea,eb,List.map_append,List.map_cons,List.append_assoc,
          List.cons_append]

/-- Multiplicities before relabeling, with each directed copy listed once. -/
def tally (edges : List (V × V)) : Amount V := fun e => (edges.count e : ℚ)

theorem represents_map (f : V ↪ A) (edges : List (V × V)) :
    Represents f (tally edges) (edges.map (Prod.map f f)) := by
  have inj : Function.Injective (Prod.map f f) := by
    intro a b eq
    exact Prod.ext (f.injective (congrArg Prod.fst eq)) (f.injective (congrArg Prod.snd eq))
  intro e
  exact congrArg (Nat.cast : ℕ → ℚ) (List.count_map_of_injective edges _ inj e).symm

variable [Fintype V]

theorem mass_tally (edges : List (V × V)) : mass (tally edges) = edges.length := by
  induction edges with
  | nil => simp [tally,mass,price]
  | cons e edges ih =>
    rcases e with ⟨i,j⟩
    simp [tally,mass,price,List.count_cons,ite_and,Finset.sum_add_distrib] at ih ⊢
    exact ih

theorem fuel_tally (edges : List (V × V)) : fuel (tally edges) = edges.length := by
  unfold fuel
  rw [mass_tally]
  rw [← Int.cast_natCast, Rat.ceil_intCast]
  simp

/-- All additional iterations after the stack is emptied are identities. -/
theorem run_eq (order : List V) (s : V) (h : Represents f x es) (len : es.length = fuel x) :
    run (order.map f) (f s) es = (euler order s x).map f := by
  obtain ⟨rest,_,lr,hr⟩ := simulate order (fuel x) s h [] []
  have ticks : 2*es.length+1 = traceCalls order (fuel x) s x + 2*rest.length := by
    rw [traceCalls_eq]
    omega
  rw [run,ticks,start,len,loop_add,hr,loop_done]
  exact List.append_nil _

theorem run_map (f : V ↪ A) (order : List V) (s : V) (edges : List (V × V)) :
    run (order.map f) (f s) (edges.map (Prod.map f f)) =
      (euler order s (tally edges)).map f :=
  run_eq order s (represents_map f edges) ((List.length_map _).trans (fuel_tally edges).symm)

omit [Fintype V] in
theorem shortcut_map (f : V ↪ A) (s t : V) (xs : List V) :
    shortcut (f s) (f t) (xs.map f) = (shortcut s t xs).map f := by
  rw [shortcut,shortcut,List.filter_map,List.dedup_map_of_injective f.injective]
  simp only [Function.comp_def,ne_eq,f.injective.eq_iff]

end ATSP.Runtime.EulerStack
