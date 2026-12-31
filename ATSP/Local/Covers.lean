/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Reservation
public import ATSP.Scaled.Tariff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Realizing ordinary and moving gates with their integral charges

Both possibilities for the moving gate are covered. The shift on the
two central arcs cancels, including when one of the central charges is
negative.
-/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path Scaled

variable {V : Type*} [DecidableEq V] [Fintype V] {B T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {τ L W U : ℚ} {H : Node x Y}

def Rates.tariff (a : Rates V) (move : Bool) (shift : ℚ) : Tariff V :=
  ⟨a.left,a.right,a.core,move,shift⟩

theorem Plan.sites (p : Plan (capacity x φ T) τ) (q r : Port V) (g : G V)
    (hq : 0 < p.arrive q g) (hr : 0 < p.depart r g) :
    q.2.2.2 ∈ T ∧ r.2.2.2 ∈ T := by
  refine ⟨(capacity_loc q ((hq.trans_le (single_le_sum (f := p.arrive q)
    (fun j _ => p.arrive_nn q j) (mem_univ g))).trans_le (p.space q))).1,?_⟩
  have pos := hr.trans_le (single_le_sum (f := p.depart r) (fun j _ => p.depart_nn r j)
    (mem_univ g))
  rw [← p.ports r] at pos
  exact (capacity_loc r (pos.trans_le (p.space r))).1

theorem host_route (H : Node x Y) {a b : V} {i j : List V} (hi : Route x H.zone a H.i i)
    (hj : Route x H.zone H.j b j) :
    ∃ l, Route x H.zone a b l ∧ Network.charge (ATSP.Path.toll Y) a l =
      Network.charge (ATSP.Path.toll Y) a i + H.W + Network.charge (ATSP.Path.toll Y) H.j j ∧
      ((H.i :: H.l).toFinset ⊆ (a :: l).toFinset ∧
        ∃ i j, Route x H.zone a H.i i ∧ Route x H.zone H.j b j ∧ l = i ++ (H.l ++ j)) := by
  refine ⟨_,hi.append (H.route.append hj),?_,?_,i,j,hi,hj,rfl⟩
  · rw [hi.walk.charge_append,H.route.walk.charge_append,Node.W,add_assoc]
  · intro v hv
    apply List.mem_toFinset.mpr
    rw [← List.cons_append]
    rcases List.mem_cons.mp (List.mem_toFinset.mp hv) with rfl|hm
    · exact List.mem_append_left _ (Cover.Interval.last_mem hi.walk)
    · exact List.mem_append_right _ (List.mem_append_left _ hm)

theorem flat_covers (p : Plan (capacity x φ H.zone) τ) (h : Diameter x Y H.zone H.i H.j L) :
    ((Rates.flat H.W L).tariff false 0).Covers p H := by
  intro used g q r hq hr _
  obtain ⟨a,b⟩ := p.sites q r g hq hr
  by_cases hg : g = core V
  · subst g
    obtain ⟨i,hi,wi⟩ := h.bounded _ a _ H.route.start
    obtain ⟨j,hj,wj⟩ := h.bounded _ H.route.stop _ b
    obtain ⟨l,hl,cost,vis⟩ := host_route H hi hj
    refine ⟨l,hl,?_,fun _ => vis⟩
    simp only [Rates.tariff,Rates.flat,Tariff.shift,core,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    linarith only [cost,wi,wj]
  obtain ⟨l,hl,cost⟩ := h.bounded _ a _ b
  refine ⟨l,hl,?_,fun he => False.elim (hg he)⟩
  rcases g with (_|v)|a
  · exact False.elim (hg rfl)
  all_goals simpa [Rates.tariff,Rates.flat,Tariff.shift] using cost

structure Venue (H : Node x Y) (L W U : ℚ) (dist : V → V → ℚ) : Prop where
  walk : H.W = L*W
  travel : ∀ a ∈ H.zone, ∀ b ∈ H.zone, ∃ l, Route x H.zone a b l ∧
    Network.charge (ATSP.Path.toll Y) a l ≤ L*dist a b
  bounded : ∀ a ∈ H.zone, ∀ b ∈ H.zone, L*dist a b ≤ L
  arms : ∀ a ∈ H.zone, ∀ b ∈ H.zone, L*dist a H.i + L*dist H.j b ≤ L*U

def rateAt (H : Node x Y) (W L U : ℚ) (d : V → V → ℚ) (move : Bool) :=
  (Rates.special W L U d H.i H.j move).tariff move (H.W+L*U-L)

theorem special_covers {d : V → V → ℚ} (move : Bool) (p : Plan (capacity x φ H.zone) τ)
    (h : Venue H L W U d) (off : move = false → ∀ q, p.arrive q (swing V) = 0) :
    (rateAt H W L U d move).Covers p H := by
  intro used g q r hq hr swing_used
  obtain ⟨a,b⟩ := p.sites q r g hq hr
  obtain ⟨l,hl,cost⟩ := h.travel _ a _ b
  obtain ⟨i,hi,wi⟩ := h.travel _ a _ H.route.start
  obtain ⟨j,hj,wj⟩ := h.travel _ H.route.stop _ b
  obtain ⟨m,hm,eq,vis⟩ := host_route H hi hj
  rcases g with (_|(_|_))|⟨u,v⟩
  · cases move
    · refine ⟨m,hm,?_,fun _ => vis⟩
      simp [rateAt,Rates.tariff,Rates.special,Tariff.shift]
      linarith only [eq,wi,wj,h.walk]
    cases used
    · refine ⟨m,hm,?_,fun _ => vis⟩
      simp [rateAt,Rates.tariff,Rates.special,Tariff.shift]
      linarith only [eq,wi,wj,h.walk,h.arms _ a _ b]
    · refine ⟨l,hl,?_,by simp [rateAt,Rates.tariff,Tariff.host,swing]⟩
      simp [rateAt,Rates.tariff,Rates.special,Tariff.shift,swing,core]
      linarith only [cost,h.walk,h.bounded _ a _ b]
  · exact False.elim (((p.unused q).1).not_gt hq)
  · obtain rfl := swing_used rfl
    cases move
    · exact False.elim ((off rfl q).not_gt hq)
    · refine ⟨m,hm,?_,fun _ => vis⟩
      simp [rateAt,Rates.tariff,Rates.special,Tariff.shift,swing,core]
      linarith only [eq,wi,wj]
  · obtain rfl := p.fixed_in _ _ _ hq
    obtain rfl := p.fixed_out _ _ _ hr
    refine ⟨l,hl,?_,?_⟩
    · simpa [rateAt,Rates.tariff,Rates.special,Tariff.shift,swing,core] using cost
    · simp [rateAt,Rates.tariff,Tariff.host,swing,core]
      split <;> simp

end ATSP.Local
