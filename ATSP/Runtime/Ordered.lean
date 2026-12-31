/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.StripsPositions

/-! # The ledger with a prescribed gate order

Only the pairing changes. Transfer the list computations to the resulting
packet type without changing any arc, coordinate, action, or weight.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime
open Finset Network Network.Portions Network.Stages Scaled Compact

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n k d s : ℕ} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ}

/-- Pair the two gate distributions using cumulative sums in the order
induced by the supplied list of vertices. -/
def ordered (vs : List V) (full : ∀ i, i ∈ vs) (D : Ledger x T σ τ) : Ledger x T σ τ :=
  { D with pair := fun i =>
      Strips.paired (Strips.order vs) (Strips.order_full full) (Strips.order_nodup vs) (D.p i) }

namespace Ordered
variable (vs : List V) (full : ∀ i, i ∈ vs) (D : Ledger x T σ τ)

/-- Construct the ordered ledger directly from its local data when no
prior pairing is available. -/
def fromPlans (hx : TourFeasible x) (hσ : 0 < σ) (hu : σ * τ = 1)
    (φ : Fin n → Amount V) (hs : ∀ i e, 0 ≤ φ i e ∧ φ i e ≤ x e)
    (p : ∀ i, Local.Plan (Local.capacity x (φ i) (T i)) τ) : Ledger x T σ τ :=
  ⟨hx,hσ,hu,φ,hs,p,fun i =>
    Strips.paired (Strips.order vs) (Strips.order_full full) (Strips.order_nodup vs) (p i)⟩

theorem fromPlans_eq :
    fromPlans (T := T) vs full D.feasible D.pos D.unit D.φ D.split D.p = ordered vs full D := rfl

theorem idempotent : ordered vs full (ordered vs full D) = ordered vs full D := rfl

theorem marks_eq (i : Fin n) (b : Bool) (e : V × V) :
    (Strips.marks (Strips.order vs) D i b e).toFinset = (ordered vs full D).marks i b e := by
  rw [Strips.marks,Strips.Tiles.points,List.toFinset_append,
    Strips.Tiles.amount_eq (Strips.order_full full) (Strips.order_nodup vs),
    Strips.points_eq (Strips.order_full full) (Strips.order_nodup vs),
    Strips.points_eq (Strips.order_full full) (Strips.order_nodup vs)]
  rfl

theorem positions_eq : (Strips.positions vs D).toFinset = (ordered vs full D).positions := by
  apply Subset.antisymm
  · intro t ht
    rcases List.mem_cons.mp (List.mem_toFinset.mp ht) with rfl|ht
    · exact (ordered vs full D).zero
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
      exact (ordered vs full D).full e
    · obtain ⟨⟨i,b,e⟩,_,he⟩ := List.mem_flatMap.mp h
      apply (ordered vs full D).sub i b e
      rw [← marks_eq]
      exact List.mem_toFinset.mpr he
  · intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact Strips.zero D vs
    rcases mem_union.mp ht with h|h
    · obtain ⟨e,_,rfl⟩ := mem_image.mp h
      exact Strips.arc_mem D full e
    · obtain ⟨⟨i,b,e⟩,_,he⟩ := mem_biUnion.mp h
      apply Strips.sub D full i b e
      rw [marks_eq vs full D]
      exact he

/-- Only the certificate of membership in the refinement changes. -/
def label : Strips.Label vs D ≃ (ordered vs full D).Label where
  toFun a := (a.1,⟨a.2.val,by rw [← positions_eq]; exact a.2.property⟩)
  invFun a := (a.1,⟨a.2.val,by rw [positions_eq vs full D]; exact a.2.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl

theorem chooseGate_eq (i : Fin n) (b : Bool) (a : Strips.Label vs D) :
    Strips.chooseGate vs D i b a = (ordered vs full D).chooseGate i b (label vs full D a) := by
  rw [Strips.chooseGate,Strips.Tiles.act,
    Strips.Tiles.amount_eq (Strips.order_full full) (Strips.order_nodup vs),
    Strips.Tiles.amount_eq (Strips.order_full full) (Strips.order_nodup vs)]
  rfl

theorem action_eq (a : Strips.Label vs D) (j : Fin (n+n)) :
    (Strips.line vs D).action a j = (ordered vs full D).line.action (label vs full D a) j := by
  simp only [Strips.line,Ledger.line,chooseGate_eq vs full D]

theorem amount_eq (a : Strips.Label vs D) :
    (Strips.line vs D).amount a = (ordered vs full D).line.amount (label vs full D a) := by
  exact congrArg (fun C => σ * (if a.2.val ≤ x a.1 then delta C a.2.val else 0))
    (positions_eq vs full D)

theorem positions_card (hn : n ≤ Fintype.card V) :
    (ordered vs full D).positions.card ≤ Dimensions.boundaries (Fintype.card V) := by
  rw [← positions_eq]
  exact (List.toFinset_card_le _).trans (Strips.positions_length D full hn)

theorem positions_bits (hx : ∀ e, Bits (x e) d)
    (ha : ∀ i a g, Bits ((D.p i).arrive a g) k) (hl : ∀ i a g, Bits ((D.p i).depart a g) k)
    {t : ℚ} (ht : t ∈ (ordered vs full D).positions) :
    Bits t (Strips.Tiles.width (Dimensions.kinds (Fintype.card V)) k d) := by
  rw [← positions_eq] at ht
  exact Strips.positions_bits D full hx ha hl ht

theorem line_bits (hx : ∀ e, Bits (x e) d) (hs : Bits σ s)
    (ha : ∀ i a g, Bits ((D.p i).arrive a g) k) (hl : ∀ i a g, Bits ((D.p i).depart a g) k)
    (a : (ordered vs full D).Label) :
    let w := Strips.Tiles.width (Dimensions.kinds (Fintype.card V)) k d
    Bits ((ordered vs full D).line.amount a) (s + (w+w+1)) := by
  obtain ⟨a,rfl⟩ := (label vs full D).surjective a
  rw [← amount_eq]
  exact Strips.line_bits D full hx hs ha hl a

end Ordered
end ATSP.Runtime
