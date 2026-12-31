/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Retain

/-! # A walk and its gate data in one call

The base and special vertex lists may differ. In particular the
special order can be the deduplicated base order. Forgetting the
stored data recovers the original picker exactly.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Retain
open Finset ATSP.Path ATSP.Local Prices Deletion Rank ATSP.Certificate.Tour
open ATSP.Prices.Compact (Point prices)
open Process (Walk)
open ATSP.Runtime.Decision (Trial Source Request)

variable {V : Type} [DecidableEq V] [Fintype V] {B S T W : Finset V}
    {x φ : Amount V} {p : Point V} {L K : List V} {Y : Shore B → ℚ}
    {F R : Source V} {c : DirectedMetric V} {π : V → ℚ}

abbrev Picker (V : Type) := Finset V → Finset V → Amount V → Bool → Walk V × Option (Stamp V)

def erase (P : Picker V) : Process.Picker V := fun S T φ b => (P S T φ b).1

def dispatch (r : V) (L K : List V) (full : ∀ i, i ∈ K) (x : Amount V)
    (p : Point V) (B : Finset V) (F R : Source V) : Picker V :=
  fun S T φ b =>
    if Process.call L x φ T (Sparse.edge p B) b then special r K full x φ p B S T F R
    else (Process.ordinary r L x p B S T,none)

theorem dispatch_eq (r : V) (L : List V) (full : ∀ i, i ∈ K) (x : Amount V)
    (p : Point V) (B : Finset V) (F R : Source V) :
    erase (dispatch r L K full x p B F R) =
      Process.pick r L x p B (Decision.picker r K full x p B F R) := by
  funext S T φ b
  unfold erase dispatch Process.pick
  split
  · exact special_eq _ _ _ _ _ _ _ _ _ _ _
  · rfl

structure Step (ht : Block x Y S T) (φ : Amount V) (b : Bool)
    (expected : Walk V × Option (Stamp V)) where
  walk : Walk V
  route : Route x T walk.1 walk.2.1 walk.2.2
  entry : Entry ⟨S,T,ht,walk.1,walk.2.1,walk.2.2,route⟩ φ (b = true)
  recorded : (walk,entry.tag) = expected

def Step.node {ht : Block x Y S T} {b : Bool} {w : Walk V × Option (Stamp V)}
    (z : Step ht φ b w) : Node x Y :=
  ⟨S,T,ht,z.walk.1,z.walk.2.1,z.walk.2.2,z.route⟩

abbrev Rule (x : Amount V) (Y : Shore B → ℚ) (P : Picker V) :=
  ∀ (S T : Finset V) (ht : Block x Y S T), T ≠ univ →
    ∀ (W : Finset V) (φ : Amount V), Split (level W) (W \ S) x φ → T ⊆ W \ S →
      ∀ b : Bool, Step ht φ b (P S T φ b)

theorem backward_route (H : Candidate (rev x) T) (Y : Shore B → ℚ) (S : Finset V) :
    Route x T (reverseWalk H).1 (reverseWalk H).2.1 (reverseWalk H).2.2 ∧
      (reverseWalk H).1 :: (reverseWalk H).2.2 = (H.start.val :: H.trail).reverse := by
  obtain ⟨G,hi,hj,eq,_⟩ := reverse_candidate H Y S
  have hw : reverseWalk H = Decision.walk G := by
    simp only [reverseWalk,Decision.walk,← eq,List.tail_cons,hi,hj]
  rw [hw]
  exact ⟨G.path,eq⟩

def rule (r : V) (base : ∀ i, i ∈ L) (full : ∀ i, i ∈ K) (nd : K.Nodup)
    (h : System 0 (arcCost c) x (prices p B) π) (hx : TourFeasible x)
    (hf : Decision.Covers K x p B F) (hr : Decision.Covers K (rev x) p B R) :
    Rule x (prices p B) (dispatch r L K full x p B F R) := by
  intro S T ht proper W φ sp sub b
  have test := Process.call_spec base h ht φ b
  by_cases hc : Process.call L x φ T (Sparse.edge p B) b = true
  · have hb := (test.mp hc).1
    have need := (test.mp hc).2
    have cmp := Paths.compact_test full h.nonneg ht φ
    by_cases hn : Paths.needs K x φ T (Sparse.edge p B) = true
    · let q : Request x φ p B S T :=
        ⟨K,full,nd,c,π,h,hx,ht,proper,sp.nonneg,sp.le,sp.input_le_exit sub⟩
      let z := winner q hf (cmp.mp hn)
      have found : Decision.choose K full x φ p B S T F = some (trial z.val) := z.property
      refine ⟨Decision.walk z.val.H,z.val.H.path,.forward hb z.val rfl rfl rfl,?_⟩
      rw [dispatch,ite_eq_left hc,special,ite_eq_left hn,found]
      rfl
    · have sr := sp.reversed hx
      let q : Request (rev x) (rev (x-φ)) p B S T :=
        ⟨K,full,nd,_,_,reverse_system h hx,rev_feasible hx,reverse_block ht,proper,
          sr.nonneg,sr.le,sr.input_le_exit sub⟩
      let z := winner q hr (need.resolve_left (mt cmp.mpr hn))
      have found : Decision.choose K full (rev x) (rev (x-φ)) p B S T R =
          some (trial z.val) := z.property
      have back := backward_route z.val.H (prices p B) S
      refine ⟨reverseWalk z.val.H,back.1,.backward hb z.val rfl rfl back.2,?_⟩
      rw [dispatch,ite_eq_left hc,special,ite_eq_right hn,found]
      rfl
  · let w := Process.ordinary r L x p B S T
    let D := Paths.level L x T (Sparse.edge p B)
    have hw : ∃ a : Route x T w.1 w.2.1 w.2.2,
        Node.Ordinary ⟨S,T,ht,w.1,w.2.1,w.2.2,a⟩ ∧ Diameter x (prices p B) T w.1 w.2.1 D := by
      obtain ⟨i,j,eq,hi,hj,hd⟩ := Paths.diameter_spec base h.nonneg ht
      obtain ⟨hp,simple,once,bound⟩ := Paths.interval_spec base ht h hi hj
      unfold w Process.ordinary D Paths.level
      rw [Sparse.edge_eq,eq]
      exact ⟨hp,⟨simple,once,bound,_,hd⟩,hd⟩
    have route : Route x T w.1 w.2.1 w.2.2 := by obtain ⟨a,_⟩ := hw; exact a
    have reg := hw.choose_spec
    refine ⟨w,route,.regular D reg.2 ⟨reg.1,fun hb =>
      ⟨fun z => hc (test.mpr ⟨hb,.inl z⟩),fun z => hc (test.mpr ⟨hb,.inr z⟩)⟩⟩,?_⟩
    rw [dispatch,ite_eq_right hc]
    rfl

end ATSP.Runtime.Retain
