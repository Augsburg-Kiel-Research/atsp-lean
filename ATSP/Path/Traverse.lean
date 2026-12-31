/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Locations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Traversing ordinary gates and physical pieces in the true direction -/

@[expose] public section
noncomputable section
namespace ATSP.Path.Rooted
open Finset Prices Network Deletion

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
variable {hx : PathFeasible s t x} {R : Finset V} {Y : Shore {s,t} → ℚ}
variable {P : ReturnPlan hx R} {π : V → ℚ} {c : DirectedMetric V}

def endsAt (t : V) (o : Bool) (a b : Option V) := orient o (a.getD t,b.getD t)

theorem oriented_route {o : Bool} {v : V} {a b : Option V} {l : List (Option V)}
    (h : Route (directed o hx) (embed (component x v)) a b l)
    (Y : Shore {s,t} → ℚ) (R : Finset V) :
    ∃ m, SupportWalk x (endsAt t o a b).1 (endsAt t o a b).2 m ∧
      Network.charge (toll Y) (endsAt t o a b).1 m =
        Network.charge (toll (prices x R Y)) a l ∧
      ∀ k ∈ a :: l, k.getD t ∈ (endsAt t o a b).1 :: m := by
  cases a with
  | none => exact (none_out h.start).elim
  | some i =>
    cases b with
    | none => exact (none_out h.stop).elim
    | some j =>
      cases o with
      | false =>
        obtain ⟨m,rfl,hm,he⟩ := project Y R h
        refine ⟨m,hm.walk,he.symm,?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl|hk
        · exact List.mem_cons_self
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hk
        exact List.mem_cons_of_mem _ hu
      | true =>
        obtain ⟨p,hp,eq,hc⟩ := turn_route (prices x R Y) h
        obtain ⟨m,rfl,hm,he⟩ := project Y R hp
        refine ⟨m,hm.walk,he.symm.trans hc,?_⟩
        intro k hk
        have hk' : k ∈ some j :: m.map some := by rw [eq]; exact List.mem_reverse.mpr hk
        rcases List.mem_cons.mp hk' with rfl|hk'
        · exact List.mem_cons_self
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hk'
        exact List.mem_cons_of_mem _ hu

theorem uncrossed (hx : PathFeasible s t x) (Y : Shore {s,t} → ℚ) {o : Bool} (a : Arc V)
    (ha : ¬outer x (orient o a)) (hp : 0 < directed o hx a) :
    ∃ m, SupportWalk x (endsAt t o a.1 a.2).1 (endsAt t o a.1 a.2).2 m ∧
      Network.charge (toll Y) (endsAt t o a.1 a.2).1 m ≤ tollAt Y (orient o a) := by
  have he (o : Bool) (a : Arc V) : endsAt t o a.1 a.2 =
      ((orient o a).1.getD t,(orient o a).2.getD t) := by cases o <;> rfl
  rw [he]
  change 0 < subdivide s t x (orient o a) at hp
  generalize orient o a = u at *
  rcases u with ⟨_|i,_|j⟩
  · exact (lt_irrefl _ hp).elim
  · exact (ha (by simp [outer])).elim
  · exact (ha (by simp [outer])).elim
  · exact ⟨[j],⟨List.isChain_cons_cons.mpr ⟨hp,List.isChain_singleton _⟩,rfl⟩,(add_zero _).le⟩

namespace Direction
open Network.Stages
open scoped Classical
variable {B : Direction P Y} {z : B.Z}

namespace Placement
variable (D : Placement B z)

def length (e : Joint B.E B.G) (l : List V) : Prop :=
  SupportWalk x (D.site (B.graph.edge e).1) (D.site (B.graph.edge e).2) l ∧
  Network.charge (toll Y) (D.site (B.graph.edge e).1) l ≤ B.graph.cost e

theorem geometry (e : Joint B.E B.G) :
    (D.site (B.graph.edge e).1,D.site (B.graph.edge e).2) =
      orient B.o (D.site (B.clip.raw e).1,D.site (B.clip.raw e).2) := by
  change (D.site (orient B.o (B.clip.raw e)).1,D.site (orient B.o (B.clip.raw e)).2) = _
  unfold orient
  split <;> rfl

theorem vertical (e : Joint B.E B.G)
    (h : D.site (B.clip.raw e).1 = D.site (B.clip.raw e).2) (hc : B.graph.cost e = 0) :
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
      B.routing.supports e.1 (Clip.left_pos D.free hu)
    obtain ⟨m,hm,ht⟩ := uncrossed hx Y e.1.1 ho hp
    have hg := D.geometry (.inl e)
    rw [h₁,h₂] at hg
    simp only [Line.left,Line.right,he,le_refl,lt_self_iff_false,ite_true,ite_false] at hg
    have hs : B.graph.cost (.inl e) = tollAt Y (B.realArc e) := ite_eq_left ⟨he,ho⟩
    refine ⟨m,?_⟩
    rw [length,(Prod.mk.inj hg).1,(Prod.mk.inj hg).2,hs]
    exact ⟨hm,ht⟩
  · refine ⟨[],D.vertical _ ?_ (ite_eq_right (fun h => he h.1))⟩
    rw [h₁,h₂]
    simp only [Line.left,Line.right,le_iff_lt_or_eq,he,or_false]

theorem gate (g : B.G) (hg : Clip.gateFlow z g ≠ 0) :
    ∃ m, D.length (.inr (.inr g)) m ∧
      ∃ l, Route (directed B.o hx) (B.f g.1).zone (D.a g) (D.b g) l ∧
        Deletion.demand B.f g ⊆ (D.a g :: l).toFinset ∧
        ∀ k ∈ D.a g :: l, k.getD t ∈ D.site (B.graph.edge (.inr (.inr g))).1 :: m := by
  obtain ⟨ha,hb⟩ := D.ports g hg
  obtain ⟨l,hl,hcost,hd⟩ := passage B.diam g ha hb
  obtain ⟨m,hm,he,hv⟩ := oriented_route (hl.mono (B.located g.1)) Y R
  have eq := Prod.mk.inj (D.geometry (.inr (.inr g)))
  refine ⟨m,?_,l,hl,hd,?_⟩
  · rw [length,eq.1,eq.2]
    exact ⟨hm,he.trans_le hcost⟩
  · rw [eq.1]
    exact hv

end Placement
end Direction
end ATSP.Path.Rooted
