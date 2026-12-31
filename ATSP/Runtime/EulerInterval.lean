/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerAttach
public import ATSP.Runtime.Normalize

/-!
# Repairing a single interval in a support walk

Two first-hit indices identify the last and first visits to the shore.
The intervening part is replaced by the fixed zero-cost search, preserving
its tie rule. The prefix and suffix are copied without modification.
-/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.EulerPaths
open ATSP.Machine Turing.MultiTapeTM Paths

variable {V A : Type} [DecidableEq A] [DecidableEq V] [Fintype V]

def hit (S l : List A) := l.findIdx fun i => decide (i ∈ S)

def inward (L : List A) (X : Matrix A) (S : List A) (n : ℕ) (s t : A) (l : List A) :=
  let k := hit S (s :: l)
  if k < l.length then l.take k ++ connect L X S [] n (((s::l).drop k).headD t) t
  else l

def repair (L : List A) (X : Matrix A) (S : List A) (n : ℕ) (s : A) (r : List A) :=
  let k := hit S r
  let v := r.drop k
  if k < r.length then inward L X S n s (v.headD s) v.reverse ++ (r.take k).reverse
  else r.reverse

variable {x : Amount V} {D : Finset V} {X : Matrix A} {S : List A} {f : V ↪ A}

theorem hit_cons (S : List A) (i : A) (l : List A) :
    hit S (i::l) = if i ∈ S then 0 else hit S l + 1 := by
  simp [hit,List.findIdx_cons]

theorem zero_eq (hx : ∀ i j, value X (f i,f j) = x (i,j))
    (hr : ∀ i, f i ∈ S ↔ i ∈ D) (L : List V) (s t : V) :
    connect (L.map f) X S [] (Fintype.card V) (f s) (f t) =
      ((shortest L x D (fun _ _ => 0) s t).getD []).map f := by
  have hc : ∀ i j, fee [] (f i) (f j) = 0 := fun _ _ => rfl
  rw [connect,search_eq hx hr hc]
  cases shortest L x D (fun _ _ => 0) s t <;> rfl

theorem inward_eq (hx : ∀ i j, value X (f i,f j) = x (i,j))
    (hr : ∀ i, f i ∈ S ↔ i ∈ D) (L : List V) (s t : V) (l : List V) :
    inward (L.map f) X S (Fintype.card V) (f s) (f t) (l.map f) =
      (toInside L x D t s l).map f := by
  induction l generalizing s with
  | nil => simp [inward,toInside]
  | cons i l ih =>
    rw [inward,List.map_cons,hit_cons,toInside]
    by_cases h : s ∈ D
    · simp [h,(hr s).mpr h,zero_eq hx hr]
    · have h' := mt (hr s).mp h
      rw [ite_eq_right h',ite_eq_right h,List.map_cons,← ih,inward]
      simp only [List.length_cons,Nat.succ_lt_succ_iff,List.take_succ_cons,List.drop_succ_cons,
        List.cons_append]
      split <;> rfl

theorem repair_eq (hx : ∀ i j, value X (f i,f j) = x (i,j))
    (hr : ∀ i, f i ∈ S ↔ i ∈ D) (L : List V) (s : V) (r : List V) :
    repair (L.map f) X S (Fintype.card V) (f s) (r.map f) =
      (repairReverse L x D s r).map f := by
  induction r with
  | nil => simp [repair,repairReverse]
  | cons i r ih =>
    rw [repair,List.map_cons,hit_cons,repairReverse]
    by_cases h : i ∈ D
    · rw [ite_eq_left ((hr i).mpr h),ite_eq_left h]
      simp only [List.length_cons,Nat.zero_lt_succ,ite_true,List.drop_zero,List.headD_cons,
        List.take_zero,List.reverse_nil,List.append_nil]
      rw [← List.map_cons,← List.map_reverse,inward_eq hx hr,List.reverse_cons]
    · rw [ite_eq_right (mt (hr i).mp h),ite_eq_right h,List.map_append,← ih,repair]
      simp only [List.length_cons,Nat.succ_lt_succ_iff,List.take_succ_cons,List.drop_succ_cons,
        List.reverse_cons,List.map_singleton]
      split
      · rw [List.append_assoc]
      rfl

variable {Ω : Type*} {R : Type} [Code R] [Code A] {e : Ω → R}
    {L l reg : Ω → List A} {M : Ω → Matrix A} {n : Ω → ℕ} {s t : Ω → A}

theorem hit_time (hd : Runs e reg) (hl : Runs e l) :
    Runs e (fun x => hit (reg x) (l x)) := by
  have h := hl.select (fun x i => decide (i ∈ reg x)) (hd.capture.member Runs.slot)
  apply ((h.pair (.const true)).call (ComputableInPolyTime.idxOf code)).congr
  intro x
  simp [hit,List.idxOf,List.findIdx_map,Function.comp_def]

theorem inward_time (hL : Runs e L) (hx : Runs e M) (hd : Runs e reg)
    (hn : Runs e n) (hs : Runs e s) (ht : Runs e t) (hl : Runs e l) :
    Runs e (fun x => inward (L x) (M x) (reg x) (n x) (s x) (t x) (l x)) := by
  have k := hit_time hd (hs.cons hl)
  have path := connect_time hL hx hd (.const []) hn (((hs.cons hl).drop k).headD ht) ht
  exact (k.ltN hl.count).branch ((hl.take k).append path) hl

theorem repair_time (hL : Runs e L) (hx : Runs e M) (hd : Runs e reg)
    (hn : Runs e n) (hs : Runs e s) (hl : Runs e l) :
    Runs e (fun x => repair (L x) (M x) (reg x) (n x) (s x) (l x)) := by
  have k := hit_time hd hl
  have v := hl.drop k
  have path := inward_time hL hx hd hn hs (v.headD hs) v.reverse
  exact (k.ltN hl.count).branch (path.append (hl.take k).reverse) hl.reverse

end ATSP.Runtime.EulerPaths
