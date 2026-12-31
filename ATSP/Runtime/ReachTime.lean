/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.LevelTime
public import ATSP.Runtime.Reach
public import ATSP.Machine.RuntimeIteration

/-! # Strong components on the binary tape model

One search is a sequence of n set updates. A reachable-set record
contains at most n labels, each smaller than n. The same size bound
works for both directions and does not depend on the rational arc loads.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
namespace ATSP.Runtime.Reach
open ATSP.Machine Pricing Finset Turing.MultiTapeTM

abbrev HasGraph {Ω : Type*} {R : Type} [Code R] (e : Ω → R)
    {n : Ω → ℕ} (a : ∀ x, Amount (Fin (n x))) :=
  Runs e (fun x => (n x,Flat.vector (a x)))

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {a : ∀ x, Amount (Fin (n x))} {s u v : ∀ x, Fin (n x)}
    {D T : ∀ x, Finset (Fin (n x))}

theorem flow_time (ha : HasGraph e a) (hu : Runs e (fun x => (u x).val))
    (hv : Runs e (fun x => (v x).val)) :
    Runs e (fun x => a x (u x,v x)) :=
  (val_time ha.fst ha.snd hu hv).congr fun _ => val_vector _ _ _

theorem adj_time (ha : HasGraph e a) (hd : HasVertices e D)
    (hu : Runs e (fun x => (u x).val)) (hv : Runs e (fun x => (v x).val)) :
    Runs e (fun x => decide (adj (a x) (D x) (u x) (v x))) :=
  (hd.mem (i := u) hu).conj ((hd.mem (i := v) hv).conj
    ((Runs.const 0).lt (flow_time ha hu hv)))

abbrev directed {m : ℕ} (rev : Bool) (x : Amount (Fin m)) (D : Finset (Fin m))
    (i j : Fin m) :=
  if rev then adj x D j i else adj x D i j

theorem dir_time (rev : Bool) (ha : HasGraph e a) (hd : HasVertices e D)
    (hu : Runs e (fun x => (u x).val)) (hv : Runs e (fun x => (v x).val)) :
    Runs e (fun x => decide (directed rev (a x) (D x) (u x) (v x))) := by
  cases rev
  · simpa only [directed,Bool.false_eq_true,ite_false] using adj_time ha hd hu hv
  · simpa only [directed,ite_true] using adj_time ha hd hv hu

attribute [local instance 5000] Finset.decidableExistsAndFinsetCoe

theorem into_time (rev : Bool) (ha : HasGraph e a) (hd : HasVertices e D)
    (ht : HasVertices e T) (hv : Runs e (fun x => (v x).val)) :
    Runs e (fun x => decide (∃ i ∈ T x, directed rev (a x) (D x) i (v x))) := by
  refine ht.existsMem (fun x i => directed rev (a x) (D x) i (v x)) ?_
  exact dir_time (e := setRead T e (fun x => vertex (n x)))
    (a := fun u => a u.w) (D := fun u => D u.w)
    (u := fun u => u.item) (v := fun u => v u.w) rev ha.capture hd.capture HasSet.item hv.capture

theorem step_time (rev : Bool) (ha : HasGraph e a) (hd : HasVertices e D)
    (ht : HasVertices e T) :
    HasVertices e (fun x => step (directed rev (a x) (D x)) (T x)) := by
  refine ht.union ((vertices ha.fst).filter
    (fun x v => ∃ i ∈ T x, directed rev (a x) (D x) i v) ?_)
  exact into_time (e := setRead (fun x => (univ : Finset (Fin (n x)))) e (fun x => vertex (n x)))
    (a := fun u => a u.w) (D := fun u => D u.w)
    (T := fun u => T u.w) (v := fun u => u.item) rev ha.capture hd.capture ht.capture HasSet.item

theorem set_bits {m : ℕ} (S : Finset (Fin m)) :
    bits (pack (vertex m) S) ≤ m * (2*m+1) := by
  refine bits_map (l := ordered (vertex m) S) (f := vertex m) ?_ ?_
  · rw [ordered_length]
    exact (card_le_univ _).trans_eq (Fintype.card_fin m)
  · intro j _
    rw [bits_nat]
    exact j.isLt.le

theorem search_time (rev : Bool) (ha : HasGraph e a) (hd : HasVertices e D)
    (hs : Runs e (fun x => (s x).val)) :
    HasVertices e (fun x => search (directed rev (a x) (D x)) (s x)) := by
  let f := fun x => run (directed rev (a x) (D x)) (s x)
  let state := fun x i => pack (vertex (n x)) (f x i)
  have init : Runs e (fun x => state x 0) := by
    have h₀ : HasVertices e (n := n) (fun _ => ∅) :=
      HasSet.empty (a := fun x => vertex (n x))
    exact h₀.insert (i := s) hs
  have next : Runs (iterInput e n state) (fun u => state u.w (u.i+1)) :=
    step_time (e := iterInput e n state) (a := fun u => a u.w) (D := fun u => D u.w)
      (T := fun u => f u.w u.i) rev ha.outer hd.outer Runs.prev
  have h := ha.fst.bound
  have size := h.mul (((PolyBounded.const 2).mul h).add (.const 1))
  apply (ha.fst.iter state init next size (fun _ _ _ => set_bits _)).congr
  intro x
  simp only [state,f,search,Fintype.card_fin]

theorem scc_time (ha : HasGraph e a) (hd : HasVertices e D)
    (hs : Runs e (fun x => (s x).val)) :
    HasVertices e (fun x => scc (a x) (D x) (s x)) := by
  apply ((search_time false ha hd hs).inter (search_time true ha hd hs)).congr
  intro x
  apply congrArg (pack (vertex (n x)))
  ext i
  simp only [scc,component,mem_inter,mem]
  rfl

end ATSP.Runtime.Reach
