/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Open
public import ATSP.Runtime.Needs
public import ATSP.Runtime.NormalizeBlocks

/-! # The walk rule for a compact price table

The ordinary branch computes the diameter and normalizes a path
between its endpoints. Only a clear block passing the load test
in one of the two orientations invokes the special walk picker.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.Process
open Finset Prices Deletion Rank Local
open ATSP.Prices.Compact (Point prices)
variable {V : Type} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {p : Point V}
    {π : V → ℚ} {c : DirectedMetric V} {L : List V}

def ordinary (r : V) (L : List V) (x : Amount V) (p : Point V) (B S T : Finset V) : Walk V :=
  match Paths.farthest L x T (Sparse.edge p B) with
  | none => (r,r,[])
  | some (i,j) => (i,j,Paths.interval L x p B S T i j)

theorem ordinary_spec (r : V) (full : ∀ i, i ∈ L)
    (h : System 0 (arcCost c) x (prices p B) π) (ht : Block x (prices p B) S T) :
    ∃ i j l, ordinary r L x p B S T = (i,j,l) ∧
      ∃ a : ATSP.Path.Route x T i j l, Node.Ordinary ⟨S,T,ht,i,j,l,a⟩ := by
  obtain ⟨i,j,eq,hi,hj,hd⟩ := Paths.diameter_spec full h.nonneg ht
  obtain ⟨hr,nd,ho,hw⟩ := Paths.interval_spec full ht h hi hj
  refine ⟨i,j,_,?_,hr,nd,ho,hw,_,hd⟩
  rw [ordinary,Sparse.edge_eq,eq]

def call (L : List V) (x φ : Amount V) (T : Finset V) (w : V → V → ℚ) (b : Bool) :=
  b && (Paths.needs L x φ T w || Paths.needs L (rev x) (rev (x-φ)) T w)

theorem call_spec (full : ∀ i, i ∈ L)
    (h : System 0 (arcCost c) x (prices p B) π) (ht : Block x (prices p B) S T)
    (φ : Amount V) (b : Bool) :
    call L x φ T (Sparse.edge p B) b = true ↔ b = true ∧
      (Needs x φ (prices p B) T ∨ Needs (rev x) (rev (x-φ)) (prices p B) T) := by
  rw [call,Bool.and_eq_true,Bool.or_eq_true,Paths.compact_test full h.nonneg ht,
    Paths.compact_test full h.nonneg (reverse_block ht)]

def pick (r : V) (L : List V) (x : Amount V) (p : Point V) (B : Finset V)
    (special : Picker V) : Picker V :=
  fun S T φ b => if call L x φ T (Sparse.edge p B) b then special S T φ b
    else ordinary r L x p B S T

def Special (x : Amount V) (Y : Shore B → ℚ) (special : Picker V) : Prop :=
  ∀ (S T : Finset V) (ht : Block x Y S T), T ≠ univ →
    ∀ (W : Finset V) (φ : Amount V), Split (level W) (W \ S) x φ → T ⊆ W \ S →
      (Needs x φ Y T ∨ Needs (rev x) (rev (x-φ)) Y T) →
      ∃ i j l, special S T φ true = (i,j,l) ∧
        ∃ a : ATSP.Path.Route x T i j l, Chosen ⟨S,T,ht,i,j,l,a⟩ φ True

theorem pick_spec (r : V) (full : ∀ i, i ∈ L) {special : Picker V}
    (h : System 0 (arcCost c) x (prices p B) π) (hs : Special x (prices p B) special) :
    Meets x (prices p B) Chosen (pick r L x p B special) := by
  intro S T ht proper W φ sp sub b
  rw [pick]
  split
  · next hc =>
    obtain ⟨rfl,need⟩ := (call_spec full h ht φ b).mp hc
    obtain ⟨i,j,l,eq,a,done⟩ := hs S T ht proper W φ sp sub need
    exact ⟨i,j,l,eq,a,by simpa only [eq_self] using done⟩
  · next hc =>
    obtain ⟨i,j,l,eq,a,ho⟩ := ordinary_spec r full h ht
    refine ⟨i,j,l,eq,a,.inl ⟨ho,fun hb => ?_⟩⟩
    exact ⟨fun f => hc ((call_spec full h ht φ b).mpr ⟨hb,.inl f⟩),
      fun f => hc ((call_spec full h ht φ b).mpr ⟨hb,.inr f⟩)⟩

end ATSP.Runtime.Process
