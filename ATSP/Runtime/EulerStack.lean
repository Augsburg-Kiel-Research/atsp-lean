/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Init

/-!
# An explicit stack for directed Euler walks

Every pending call records its remaining depth and its origin. When the call
takes an arc, the call at the head of the arc is processed first. Returning
from a call prepends its origin to the output, so the second, local excursion
appears before the arc in the final walk. There is one record per arc copy,
including loops and parallel copies.
-/

@[expose] public section
namespace ATSP.Runtime.EulerStack

universe u

abbrev State (A : Type u) := List (Nat × A) × List A × List (A × A)

variable {A : Type u}

def start (s : A) (es : List (A × A)) : State A := ([(es.length,s)],[],es)

variable [DecidableEq A]

def next (order : List A) (s : A) (es : List (A × A)) : Option A :=
  order.find? fun v => decide ((s,v) ∈ es)

def step (order : List A) : State A → State A
  | ([],ys,es) => ([],ys,es)
  | ((0,s)::st,ys,es) => (st,s::ys,es)
  | ((n+1,s)::st,ys,es) =>
    match next order s es with
    | none => (st,s::ys,es)
    | some v => ((n,v)::(n,s)::st,ys,es.erase (s,v))

def loop (order : List A) : Nat → State A → State A
  | 0, z => z
  | i+1, z => step order (loop order i z)

def run (order : List A) (s : A) (es : List (A × A)) : List A :=
  (loop order (2*es.length+1) (start s es)).2.1.tail

theorem loop_add (order : List A) (i j : Nat) (z : State A) :
    loop order (i+j) z = loop order j (loop order i z) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,loop,ih,loop]

theorem loop_done (order : List A) (i : Nat) (ys : List A) (es : List (A × A)) :
    loop order i ([],ys,es) = ([],ys,es) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [loop,ih,step]

structure Safe (vertices : List A) (edges : List (A × A)) (i : Nat) (z : State A) : Prop where
  size : z.1.length + z.2.1.length ≤ i+1
  frame : ∀ p ∈ z.1, p.1 ≤ edges.length ∧ p.2 ∈ vertices
  written : z.2.1 ⊆ vertices
  residual : z.2.2.Sublist edges

variable {s : A} {order : List A} {edges : List (A × A)} {i : Nat} {z : State A}

omit [DecidableEq A] in
theorem Safe.init : Safe (s::order) edges 0 (start s edges) :=
  ⟨Nat.le_refl _,by simp [start],List.nil_subset _,List.Sublist.refl _⟩

omit [DecidableEq A] in
private theorem Safe.pop {n : Nat} {u : A} {st : List (Nat × A)} {ys : List A}
    {es : List (A × A)} (h : Safe (s::order) edges i ((n,u)::st,ys,es)) :
    Safe (s::order) edges (i+1) (st,u::ys,es) := by
  refine ⟨?_,fun p hp => h.frame p (List.mem_cons_of_mem _ hp),?_,h.residual⟩
  · have hs := h.size
    simp only [List.length_cons] at hs ⊢
    omega
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (h.frame _ List.mem_cons_self).2
    · exact h.written ha

theorem Safe.advance (h : Safe (s::order) edges i z) :
    Safe (s::order) edges (i+1) (step order z) := by
  rcases z with ⟨_|⟨⟨_|n,u⟩,st⟩,ys,es⟩
  · exact ⟨Nat.le.step h.size,h.frame,h.written,h.residual⟩
  · exact h.pop
  · rw [step]
    split
    · exact h.pop
    · next v hv =>
      refine ⟨?_,?_,h.written,List.erase_sublist.trans h.residual⟩
      · have hs := h.size
        simp only [List.length_cons] at hs ⊢
        omega
      · have head := h.frame _ List.mem_cons_self
        have hn : n ≤ edges.length := Nat.le_trans (Nat.le_succ _) head.1
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hn,List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hv)⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hn,head.2⟩
        · exact h.frame p (List.mem_cons_of_mem _ hp)

theorem safe (order : List A) (s : A) (es : List (A × A)) (i : Nat) :
    Safe (s::order) es i (loop order i (start s es)) := by
  induction i with
  | zero => exact Safe.init
  | succ i ih => exact ih.advance

end ATSP.Runtime.EulerStack
