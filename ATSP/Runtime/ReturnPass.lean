/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnLocal

/-! # The two directional passes for return plans

Only the selected endpoint is needed by the next trial. Recompute it
from the appropriate neighbor for a fixed number of rounds. The terminal
cost is zero in either direction, so the dependence stops at the closing
incidence, also when the graph has a single strong component.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset Path Prices Prices.Compact

section Pass

variable {I : Type*} {A : I → Type*} (base : ∀ i, A i)
    (next : I → I) (step : ∀ i, A (next i) → A i)

def pass : ℕ → ∀ i, A i
  | 0 => base
  | n+1 => fun i => step i (pass n (next i))

theorem pass_stable (rank : I → ℕ)
    (stop : ∀ i, rank i ≤ rank (next i) → ∀ a b, step i a = step i b)
    (n : ℕ) (i : I) (hi : rank i < n) :
    pass base next step n i = pass base next step (n+1) i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [pass,pass]
    rcases lt_or_ge (rank (next i)) (rank i) with h|h
    · exact congrArg (step i) (ih _ (by omega))
    · exact stop i h _ _

end Pass

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {vs : List V} {hx : PathFeasible s t x} {R : Finset V}
    (C : Chain hx R) (d : Metrics x) (G : V → ℚ)

def first (x : Amount V) (v : R) : component x v.val := ⟨v.val,self_component x v.val⟩

def outContext (v : R) (u : component x (C.next v).val) (a : Exits hx v.val) :=
  if t ∈ region x v.val then 0
  else (d (C.next v).val).cost u (C.pair v a).val.1 - G (C.next v).val

theorem outContext_eq (v : R) (u : component x (C.next v).val) :
    outContext C d G v u = C.context d G v u := by
  funext a
  rw [outContext,Chain.context,region_eq]

def backward (full : ∀ i, i ∈ vs) (p : Point V) (K : ℚ) :
    Backward C (prices p {s,t}) d K G := by
  let step := fun (v : R) (u : component x (C.next v).val) =>
    (outTrial full hx p d K G v.val (outContext C d G v u)).stop
  let n := Fintype.card V + 1
  let m := pass (first (R := R) x) C.next step n
  have fixpoint (v : R) : m v = step v (m (C.next v)) := by
    let r (v : R) := Fintype.card V - (older x v.val).card
    refine pass_stable (first x) C.next step r ?_ n v (by unfold r n; omega)
    intro w h a b
    have ht : t ∈ component x w.val := by
      by_contra ht
      have hh := (C.step w).strict ht
      have hn := card_le_univ (older x (C.next w).val)
      unfold r at h
      omega
    have he : outContext C d G w a = outContext C d G w b := by
      funext i
      simp only [outContext,region_eq,ht,ite_true]
    unfold step
    rw [he]
  let l := fun v => outContext C d G v (m (C.next v))
  refine ⟨l,fun v => outTrial full hx p d K G v.val (l v),?_⟩
  intro v
  exact (outContext_eq C d G v _).trans (congrArg (C.context d G v) (fixpoint (C.next v)))

/-- Match an entrance to the preceding exit without choosing an inverse. -/
def previous (v : R) (a : Entrances hx v.val) : Exits hx (C.next.symm v).val :=
  (C.pair (C.next.symm v)).symm
    (cast (congrArg (fun w : R => Entrances hx w.val) (C.next.apply_symm_apply v).symm) a)

def inContext (v : R) (u : component x (C.next.symm v).val) (a : Entrances hx v.val) :=
  if t ∈ region x (C.next.symm v).val then 0
  else (d (C.next.symm v).val).cost (previous C v a).val.1 u - G (C.next.symm v).val

theorem inContext_eq (v : R) (f : ∀ w : R, component x w.val) (a : Exits hx v.val) :
    inContext C d G (C.next v) (f (C.next.symm (C.next v))) (C.pair v a) =
      C.backCost d G v (f v) a := by
  have aux (w : R) (hw : C.next w = C.next v) :
      (if t ∈ region x w.val then 0 else
        (d w.val).cost ((C.pair w).symm
          (cast (congrArg (fun u : R => Entrances hx u.val) hw.symm) (C.pair v a))).val.1
          (f w) - G w.val) = C.backCost d G v (f v) a := by
    obtain rfl := C.next.injective hw
    simp only [Chain.backCost,region_eq,cast_eq,Equiv.symm_apply_apply]
  exact aux _ (C.next.apply_symm_apply _)

def forward (full : ∀ i, i ∈ vs) (p : Point V) (K : ℚ) :
    Forward C (prices p {s,t}) d K G := by
  let step := fun (v : R) (u : component x (C.next.symm v).val) =>
    (inTrial full hx p d K G v.val (inContext C d G v u)).stop
  let n := Fintype.card V + 1
  let m := pass (first (R := R) x) C.next.symm step n
  have fixpoint (v : R) : m v = step v (m (C.next.symm v)) := by
    let r (v : R) := (older x v.val).card
    refine pass_stable (first x) C.next.symm step r ?_ n v (Nat.lt_succ_of_le (card_le_univ _))
    intro w h a b
    have ht : t ∈ component x (C.next.symm w).val := by
      by_contra ht
      have hh := (C.step (C.next.symm w)).strict ht
      rw [C.next.apply_symm_apply] at hh
      exact hh.not_ge h
    have he : inContext C d G w a = inContext C d G w b := by
      funext i
      simp only [inContext,region_eq,ht,ite_true]
    unfold step
    rw [he]
  let l := fun v => inContext C d G v (m (C.next.symm v))
  refine ⟨l,fun v => inTrial full hx p d K G v.val (l v),?_⟩
  intro v a
  exact (inContext_eq C d G v m a).trans (congrArg (fun u => C.backCost d G v u a) (fixpoint v))

end ATSP.Runtime.Return
