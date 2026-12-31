/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Front
public import ATSP.Path.Reorient

/-! # Source and sink components of a marked block -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Network.Portions Network.Stages Deletion

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {B S W M : Finset V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n} {σ τ : ℚ}
    {D : Ledger x (fun i => (f i).zone) σ τ}

set_option synthInstance.maxSize 512

variable {H : Fin n → Prop} {U Q : Finset V} {u v w : V} {l : List V} {b : Bool}

def direction (x : Amount V) (b : Bool) := if b then x else Rank.rev x
def inward (b : Bool) (a : V × V) := if b then a.2 else a.1
def outward (b : Bool) (a : V × V) := if b then a.1 else a.2

abbrev Tip (x : Amount V) (b : Bool) (Q U : Finset V) := Source (direction x b) Q U

namespace Tip

omit [DecidableEq V] [Fintype V] in
theorem connected (h : Tip x b Q U) : Prices.Strong x U := by
  cases b
  · exact Local.reversed_strong (x := Rank.rev x) h.strong
  exact h.strong

omit [DecidableEq V] [Fintype V] in
theorem retreat (h : Tip x b Q U) {a : V × V}
    (hu : inward b a ∈ U) (hv : outward b a ∈ Q) (hx : 0 < x a) : outward b a ∈ U :=
  h.closed hv hu (.single ⟨hv,h.subset hu,by cases b <;> exact hx⟩)

theorem port (h : Tip x b Q U) (r : Path.Route x Q u v l)
    (hw : w ∈ u :: l) (hu : w ∈ U) : outward b (u,v) ∈ U := by
  cases b
  · obtain ⟨k,hk,eq,_⟩ := Path.Rooted.turn_route (B := ∅) 0 r
    exact h.start hk (by change w ∈ v :: k; rw [eq]; exact List.mem_reverse.mpr hw) hu
  exact h.start r hw hu

theorem filled (h : Tip x b Q U) (r : Path.Route x Q u v l)
    (hv : inward b (u,v) ∈ U) (hw : w ∈ u :: l) : w ∈ U := by
  cases b
  · obtain ⟨k,hk,eq,_⟩ := Path.Rooted.turn_route (B := ∅) 0 r
    exact h.entire hk hv _ (by rw [eq]; exact List.mem_reverse.mpr hw)
  exact h.entire r hv _ hw

omit [DecidableEq V] [Fintype V] in
theorem lift_strong (b : Bool) (h : Prices.Strong x Q) : Prices.Strong (direction x b) Q := by
  cases b
  · exact Local.reversed_strong h
  exact h

theorem live_until (h : Tip x b ((f i).zone ∩ M) U)
    (hi : Exposed F H W M i) (m : Marked F W M)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (hd : Disjoint U (f j).prior) : U ⊆ live Y W (f j).prior := by
  intro v hv
  obtain ⟨hz,hm⟩ := mem_inter.mp (h.subset hv)
  obtain ⟨hw,_,hl⟩ := mem_live.mp (hi.in_live hz)
  refine mem_live.mpr ⟨hw,disjoint_left.mp hd hv,?_⟩
  intro D hD hs hv'
  rcases mem_retained.mp hD with rfl|⟨R,hp,hn,rfl⟩
  · exact hs.2 (subset_univ _)
  have prior : Disjoint R.val (f i).prior :=
    Classical.byContradiction fun hn' => hl R.val (mem_retained.mpr (.inr ⟨R,hp,hn',rfl⟩)) hs hv'
  have sub := (f i).block.whole sys hp prior (not_disjoint_iff.mpr ⟨v,hz,hv'⟩)
  have sub' : R.val ⊆ (f i).zone ∩ M :=
    fun u hu => mem_inter.mpr ⟨sub hu,m.child _ hp hs _ hv' _ hu hm⟩
  apply hn
  refine Disjoint.mono_left ?_ hd
  intro u hu
  exact h.closed (sub' hu) hv (grow (lift_strong b (sys.strong R hp)) hu hv' sub')

theorem stage (h : Tip x b ((f i).zone ∩ M) U)
    (hi : Exposed F H W M i) (m : Marked F W M)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (lt : i < j) (hd : Disjoint U (f j).prior) (hv : v ∈ U) (hz : v ∈ (f j).zone) :
    F.Above i j ∧ U ⊆ (f j).zone := by
  have hj := live_until h hi m sys hd
  have hs := (f i).progress.1.trans (F.schedule.order lt)
  have hu := (mem_inter.mp (h.subset hv)).1
  have sub := (f i).block.later (f j).block.toCell hs (not_disjoint_iff.mpr ⟨v,hu,hz⟩)
  have le := (F.owner j).2.2 _ (retained_mono Y hs (F.owner i).1) (sub.trans (F.owner i).2.1)
  have he : F.W j = W := by
    refine Subset.antisymm (hi.1.1 ▸ le) ?_
    by_contra hn
    exact (mem_live.mp (hj hv)).2.2 _ (F.owner j).1 ⟨hi.1.1 ▸ le,hn⟩ ((F.owner j).2.1 hz)
  exact ⟨⟨lt,hi.1.1.trans he.symm,sub⟩,(F.owner j).component (f j).block sys
    (he.symm ▸ hj) (connected h) (not_disjoint_iff.mpr ⟨v,hz,hv⟩)⟩

end Tip

end ATSP.Scaled
