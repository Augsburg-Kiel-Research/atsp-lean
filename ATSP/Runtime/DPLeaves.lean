/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.DPRecords

/-! # The actual calls to the restricted tour machine at the leaves -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.DP
open ATSP.Reduction ATSP.Machine

open Turing.MultiTapeTM

abbrev Parts := (m : ℕ) → DirectedMetric (Fin m) → Solver (Fin m)
abbrev Request := ℕ × List ℚ × List ℕ × ℕ

/-- A single total subroutine for all dimensions, subsets and roots. Invalid
roots are answered by the empty list, as in the definition of `embed`. -/
def Subtime (sub : Parts) : Prop :=
  ∃ g : Request → List ℕ, ComputableInPolyTime g code code ∧
    ∀ (m : ℕ) (c : DirectedMetric (Fin m)) (U : Finset (Fin m)) (i : Fin m),
      g (m,MetricTape.entries c,pack (label m) U,i.val) =
      (embed (sub m c) U i).map Fin.val

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {c : ∀ x, DirectedMetric (Fin (n x))} {sub : Parts}
    {k : ∀ x, State (Fin (n x))} {keys : ∀ x, List (State (Fin (n x)))}

theorem Subtime.run (ht : Subtime sub) (hn : Runs e n)
    (hc : Runs e (fun x => MetricTape.entries (c x)))
    {U : ∀ x, Finset (Fin (n x))} (hu : HasSet e (fun x => label (n x)) U)
    {i : ∀ x, Fin (n x)} (hi : Runs e (fun x => (i x).val)) :
    Runs e (fun x => (embed (sub (n x) (c x)) (U x) (i x)).map Fin.val) := by
  obtain ⟨_,hg,he⟩ := ht
  exact ((hn.pair (hc.pair (hu.pair hi))).call hg).congr fun _ => he _ _ _ _

theorem repair_cons (ht : Subtime sub) (hn : Runs e n)
    (hc : Runs e (fun x => MetricTape.entries (c x))) (hk : Runs e (fun x => key (k x)))
    (hne : ∀ x, (k x).2 ≠ []) :
    Scan e (fun x => repair (embed (sub (n x) (c x))) (k x).1 (k x).2) (fun _ => leg) := by
  let a := fun x => (k x).2.head (hne x)
  have he (x) : (k x).2 = a x :: (k x).2.tail := (List.cons_head_tail (hne x)).symm
  have ha : Runs e (fun x => port (a x)) := (hk.snd.headD (.const default)).congr fun x => by
    change (((k x).2.map port).headD default) = _
    conv => lhs; rw [he x]
    rfl
  have tail : Scan e (fun x => (k x).2.tail) (fun _ => port) :=
    hk.snd.tail.congr fun _ => List.map_tail.symm
  have hs := ht.run hn hc (U := fun x => (k x).1) hk.fst (i := fun x => (a x).1) ha.fst
  have hfirst := ha.fst.pair (hs.append (ha.fst.cons ha.snd.single))
  have hd : Scan e (fun x => (k x).2.tail.map Piece.direct) (fun _ => leg) :=
    tail.mapTo (fun _ => Piece.direct) (fun _ => leg) (by
      have h := Runs.item (fun x => (k x).2.tail) e (fun _ => port)
      exact h.fst.pair h.snd.single)
  apply (hfirst.cons hd).congr
  intro x
  dsimp only
  conv => rhs; rw [he x]
  simp only [repair,attachTour,leg,port,List.map_cons,List.map_append,List.map_nil]

theorem repair_time (ht : Subtime sub) (hn : Runs e n)
    (hc : Runs e (fun x => MetricTape.entries (c x))) (hk : Runs e (fun x => key (k x))) :
    Scan e (fun x => repair (embed (sub (n x) (c x))) (k x).1 (k x).2) (fun _ => leg) := by
  have hz : Runs e (fun x => decide ((k x).2 = [])) :=
    (hk.snd.equal (.const [])).congr fun _ => by simp [key]
  apply Runs.split hz
  · exact (Runs.const []).congr fun x => by dsimp only; rw [x.property]; rfl
  · exact repair_cons ht (hn.reindex Subtype.val) (hc.reindex Subtype.val)
      (hk.reindex Subtype.val) (fun x => x.property)

theorem leaves_time (ht : Subtime sub) (hn : Runs e n)
    (hc : Runs e (fun x => MetricTape.entries (c x))) (hk : Scan e keys (fun _ => key)) :
    Scan e (fun x => leaves (embed (sub (n x) (c x))) (keys x)) (fun _ => row) := by
  have h := Runs.item keys e (fun _ => key)
  exact hk.mapTo (fun x k => Entry.mk k.1 (repair (embed (sub (n x) (c x))) k.1 k.2))
    (fun _ => row) (h.fst.pair (repair_time ht hn.capture hc.capture h))

end ATSP.Runtime.DP
