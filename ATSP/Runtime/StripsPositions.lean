/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.StripsTile
import ATSP.Runtime.TariffLPBits
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Common refinement of the ordered strips of a ledger

The list includes both ends of each arc at every stage. Its raw length
before removing duplicates satisfies the same bound as the finite set.
The resulting packet amounts have a uniform rational encoding bound.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.Strips
open Finset Network Network.Portions Network.Stages Scaled Compact

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n k d s : ℕ} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ} {vs : List V}

def marks (gs : List (Local.G V)) (D : Ledger x T σ τ) (i : Fin n) (b : Bool) (e : V × V) :=
  Tiles.points gs (D.p i) (portAt b true e) (portAt b false e) (x e)

def positions (vs : List V) (D : Ledger x T σ τ) : List ℚ :=
  let L := vs.dedup
  let E := L ×ˢ L
  let gs := order vs
  let slots := List.finRange n ×ˢ ([false,true] ×ˢ E)
  0 :: (E.map x ++ slots.flatMap fun t => marks gs D t.1 t.2.1 t.2.2)

abbrev Label (vs : List V) (D : Ledger x T σ τ) := Packet V (positions vs D).toFinset

def chooseGate (vs : List V) (D : Ledger x T σ τ) (i : Fin n) (b : Bool) (a : Label vs D) :=
  Tiles.act (order vs) (D.p i) (portAt b true a.1) (portAt b false a.1) (x a.1) a.2

def line (vs : List V) (D : Ledger x T σ τ) : Line V (Label vs D) (Key V n) (n+n) where
  arc := Prod.fst
  amount a := σ * portion (positions vs D).toFinset x a
  action a := Fin.addCases (fun j => tag j.rev (chooseGate vs D j.rev false a))
    (fun i => tag i (chooseGate vs D i true a))

variable (D : Ledger x T σ τ)

theorem zero (vs : List V) : 0 ∈ (positions vs D).toFinset :=
  List.mem_toFinset.mpr (.head _)

theorem arc_mem (full : ∀ i, i ∈ vs) (e : V × V) : x e ∈ (positions vs D).toFinset := by
  apply List.mem_toFinset.mpr
  apply List.mem_cons.mpr
  apply Or.inr
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨e,List.mem_product.mpr ⟨List.mem_dedup.mpr (full _),
    List.mem_dedup.mpr (full _)⟩,rfl⟩

theorem sub (full : ∀ i, i ∈ vs) (i : Fin n) (b : Bool) (e : V × V) :
    (marks (order vs) D i b e).toFinset ⊆ (positions vs D).toFinset := by
  intro t ht
  apply List.mem_toFinset.mpr
  apply List.mem_cons.mpr
  apply Or.inr
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨(i,b,e),?_,List.mem_toFinset.mp ht⟩
  exact List.mem_product.mpr ⟨List.mem_finRange _,List.mem_product.mpr ⟨by cases b <;> simp,
    List.mem_product.mpr ⟨List.mem_dedup.mpr (full _),List.mem_dedup.mpr (full _)⟩⟩⟩

theorem positions_length (full : ∀ i, i ∈ vs) (hn : n ≤ Fintype.card V) :
    (positions vs D).length ≤ Dimensions.boundaries (Fintype.card V) := by
  have len := count (gs := vs.dedup) (fun i => List.mem_dedup.mpr (full i)) (List.nodup_dedup _)
  have size (L : List (Fin n × Bool × V × V)) :
      (L.flatMap fun t => marks (order vs) D t.1 t.2.1 t.2.2).length =
        L.length * (2 * (2 * (order vs).length + 1)) := by
    induction L with
    | nil => simp
    | cons t L ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul L.length,add_comm]
      rw [marks,Tiles.length]
  simp only [positions,List.length_cons,List.length_append,List.length_map,size,
    List.length_product,List.length_finRange,List.length_nil,len,order_length full]
  exact Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)) _) _

theorem positions_bits (full : ∀ i, i ∈ vs) (hx : ∀ e, Bits (x e) d)
    (ha : ∀ i a g, Bits ((D.p i).arrive a g) k) (hl : ∀ i a g, Bits ((D.p i).depart a g) k)
    {t : ℚ} (ht : t ∈ (positions vs D).toFinset) :
    Bits t (Tiles.width (Dimensions.kinds (Fintype.card V)) k d) := by
  rcases List.mem_cons.mp (List.mem_toFinset.mp ht) with rfl|ht
  · exact Bits.zero _
  rcases List.mem_append.mp ht with h|h
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
    exact (hx e).mono (by unfold Tiles.width; omega)
  · obtain ⟨⟨i,b,e⟩,_,he⟩ := List.mem_flatMap.mp h
    rw [← order_length full]
    exact Tiles.bits (ha i) (hl i) (hx e) he

theorem line_bits (full : ∀ i, i ∈ vs) (hx : ∀ e, Bits (x e) d) (hs : Bits σ s)
    (ha : ∀ i a g, Bits ((D.p i).arrive a g) k) (hl : ∀ i a g, Bits ((D.p i).depart a g) k)
    (a : Label vs D) :
    let w := Tiles.width (Dimensions.kinds (Fintype.card V)) k d
    Bits ((line vs D).amount a) (s + (w+w+1)) := by
  have h := (positions_bits D full hx ha hl a.2.property).sub
    (positions_bits D full hx ha hl (prev_mem (zero D vs) a.2.val))
  apply Prices.Compact.TariffLP.product_bits hs
  unfold portion delta
  split
  · rcases max_choice (0 : ℚ) (a.2.val - prev (positions vs D).toFinset a.2.val) with he|he
    · rw [he]
      exact Bits.zero _
    · rw [he]
      exact h
  · exact Bits.zero _

theorem recover_arc (full : ∀ i, i ∈ vs) (i : Fin n) (b : Bool) (e : V × V)
    (o : Bool) (f : Local.G V → ℚ) :
    (∑ j : (positions vs D).toFinset, (line vs D).amount (e,j) *
      tapValue o f (chooseGate vs D i b (e,j))) =
      (∑ g, σ * side (D.p i) o (portAt b true e) g * f g) +
      (∑ g, σ * side (D.p i) o (portAt b false e) g * f g) := by
  have h := Tiles.recover (x := x) (e := e) (order_full full) (order_nodup vs)
    (zero D vs) (sub D full i b e) (D.space i b e) o f
  simp only [line,chooseGate,mul_assoc,← mul_sum,← mul_add]
  exact congrArg (σ * ·) h

end ATSP.Runtime.Strips
