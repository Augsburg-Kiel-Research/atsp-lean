/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Reassign
public import ATSP.Path.Traverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Traversing the actual gates after moving their payments -/

set_option synthInstance.maxSize 1024

@[expose] public section
noncomputable section
namespace ATSP.Path.Rooted
open Finset Prices Network Deletion ATSP.Scaled

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
variable {hx : PathFeasible s t x} {R : Finset V} {Y : Shore {s,t} → ℚ}
variable {P : ReturnPlan hx R} {π : V → ℚ} {c : DirectedMetric V}

variable {σ τ : ℚ}

namespace Adjusted
open Network.Stages
open scoped Classical
variable {B : Adjusted P Y σ τ} {z : B.Z}

namespace Placement
variable (D : Placement B z)

def length (e : Joint B.E B.G) (l : List V) : Prop :=
  SupportWalk x (D.site (B.graph.edge e).1) (D.site (B.graph.edge e).2) l ∧
  Network.charge (toll Y) (D.site (B.graph.edge e).1) l ≤ D.rate e

theorem geometry (e : Joint B.E B.G) :
    (D.site (B.graph.edge e).1,D.site (B.graph.edge e).2) =
      orient B.o (D.site (B.clip.raw e).1,D.site (B.clip.raw e).2) := by
  change (D.site (orient B.o (B.clip.raw e)).1,D.site (orient B.o (B.clip.raw e)).2) = _
  unfold orient
  split <;> rfl

theorem vertical (e : Joint B.E B.G)
    (h : D.site (B.clip.raw e).1 = D.site (B.clip.raw e).2) (hc : D.rate e = 0) :
    D.length e [] := by
  have he := D.geometry e
  rw [h] at he
  have hh : D.site (B.graph.edge e).1 = D.site (B.graph.edge e).2 := by
    unfold orient at he
    split at he <;> exact (Prod.mk.inj he).1.trans (Prod.mk.inj he).2.symm
  exact ⟨⟨List.isChain_singleton _,hh⟩,hc.symm.le⟩

theorem physical (e : B.E) (hu : Clip.left z e ≠ 0) : ∃ l, D.length (.inl e) l := by
  obtain ⟨h₁,h₂⟩ := D.wire e hu
  by_cases hc : B.clip.cut e
  · rw [ite_eq_left hc] at h₂
    refine ⟨[],D.vertical _ (h₁.trans h₂.symm) ?_⟩
    exact ite_eq_right (fun h => h.2 (((B.cut e).mp hc).2))
  rw [ite_eq_right hc] at h₂
  by_cases he : e.2 = B.center
  · have ho : ¬ outer x (B.realArc e) := fun h => hc ((B.cut _).mpr ⟨he,h⟩)
    have hp : 0 < directed B.o hx e.1.1 :=
      B.D.supported e.1 (Clip.left_pos D.free hu)
    obtain ⟨m,hm,ht⟩ := uncrossed hx Y e.1.1 ho hp
    have hg := D.geometry (.inl e)
    rw [h₁,h₂] at hg
    simp only [Line.left,Line.right,he,le_refl,lt_self_iff_false,ite_true,ite_false] at hg
    have hs : D.rate (.inl e) = tollAt Y (B.realArc e) := ite_eq_left ⟨he,ho⟩
    refine ⟨m,?_⟩
    rw [length,(Prod.mk.inj hg).1,(Prod.mk.inj hg).2,hs]
    exact ⟨hm,ht⟩
  · refine ⟨[],D.vertical _ ?_ (ite_eq_right (fun h => he h.1))⟩
    rw [h₁,h₂]
    simp only [Line.left,Line.right,le_iff_lt_or_eq,he,or_false]

def requested (g : B.G) (l : List (Option V)) :=
  g.2 = host (B := B) z g.1 →
    ((B.f g.1).i :: (B.f g.1).l).toFinset ⊆ (D.a g :: l).toFinset

theorem gate (g : B.G) (hg : Clip.gateFlow z g ≠ 0) :
    ∃ m, D.length (.inr (.inr g)) m ∧
      ∃ l, Route (directed B.o hx) (B.f g.1).zone (D.a g) (D.b g) l ∧
        D.requested g l ∧
        ∀ k ∈ D.a g :: l, k.getD t ∈ D.site (B.graph.edge (.inr (.inr g))).1 :: m := by
  obtain ⟨q,r,hq,hr,ha,hb⟩ := D.contacts g hg
  have move (h : g.2 = swing (Option V)) : used (B := B) z g.1 = true := by
    refine decide_eq_true ?_
    rw [← h]
    exact hg
  obtain ⟨l,hl,hcost,hd⟩ := B.covers g.1 _ _ _ _ ha hb move
  rw [hq,hr] at hl hcost
  rw [hq] at hd
  obtain ⟨m,hm,he,hv⟩ := oriented_route (hl.mono (B.located g.1)) Y R
  have eq := Prod.mk.inj (D.geometry (.inr (.inr g)))
  refine ⟨m,?_,l,hl,(fun e => (hd e).1),?_⟩
  · rw [length,eq.1,eq.2]
    exact ⟨hm,he.trans_le hcost⟩
  · rw [eq.1]
    exact hv

end Placement
end Adjusted
end ATSP.Path.Rooted
