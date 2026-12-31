/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PathTags
public import ATSP.Runtime.TwinsRestrict
public import ATSP.Runtime.TwinsSolve
public import ATSP.Path.Packing
import all ATSP.Path.Packing

/-! # Packing paths on the active block labels

The existence of a pair forces the optimal penalty to vanish. The
algorithm uses the assignment, without extracting data from Menger's
theorem or enumerating the full type of vertex sets.
-/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
@[expose] public section
namespace ATSP.Runtime.PathPack
open Finset ATSP.Path Prices Prices.Compact

variable {V : Type} [DecidableEq V] [Fintype V] {s t : V} {p : Point V}
    {x c : Amount V} {π : V → ℚ}

def label (s t : V) (p : Point V) (i : V) : vertices s t p :=
  ⟨tag s t p i true,tag_mem s t p i true⟩

def link (x : Amount V) (s t : V) (p : Point V) (a b : vertices s t p) : Prop :=
  Adj x (tag s t p) a.val b.val

instance (x : Amount V) (s t : V) (p : Point V) : DecidableRel (link x s t p) := by
  intro i j
  unfold link
  infer_instance

def pack (o : BoxLP.Order V) (x : Amount V) (s t : V) (p : Point V) : Fin 2 → List (Block V) :=
  let a := label s t p s
  let b := label s t p t
  Twins.expand a b (Twins.find (order s t p o) (link x s t p) a b)

theorem assignment_size (o : BoxLP.Order V) (s t : V) (p : Point V) :
    (Twins.augmented (order s t p o)).items.length ≤ 2 * Fintype.card V + 2 := by
  rw [Twins.dimension,Fintype.card_coe,Nat.add_comm]
  exact Nat.add_le_add_right (vertices_size _ _ _) _

theorem pack_spec (o : BoxLP.Order V) (hx : PathFeasible s t x)
    (H : System (terminals s t) c x (prices p {s,t}) π)
    (ha : ∀ S, 0 < prices p {s,t} S → Avoids x S.val s t) :
    (∀ i, (Digraph.mk (Adj x (tag s t p))).IsDipath ({s},true) ({t},true)
      (pack o x s t p i)) ∧
    Digraph.InternallyDisjoint ({s},true) ({t},true) (pack o x s t p) := by
  have B := blocks H
  let a := label s t p s
  let b := label s t p t
  have hs : a.val = ({s},true) := B.source _
  have ht : b.val = ({t},true) := B.sink _
  have hne : a ≠ b := by
    intro e
    have hh := hs.symm.trans ((congrArg Subtype.val e).trans ht)
    exact hx.distinct (by simpa using hh)
  obtain ⟨P,hP,hsep⟩ := B.paths hx ha
  have h : ∃ Q, Twins.Pair (link x s t p) a b Q := by
    apply Twins.restrict_pair (R := Adj x (tag s t p)) (P := P) hne
      (fun _ _ h => endpoints h)
    · rw [hs,ht]
      exact hP
    · rw [hs,ht]
      exact hsep
  have ok := Twins.find_spec (order s t p o) hne h
  have result := Twins.expand_spec (R := Adj x (tag s t p)) ok
  rw [hs,ht] at result
  exact result

end ATSP.Runtime.PathPack
