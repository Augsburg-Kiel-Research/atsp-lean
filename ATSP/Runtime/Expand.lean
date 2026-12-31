/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Direct
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The gate expansion algorithm and its length bound -/

set_option synthInstance.maxSize 4096
@[expose] public section
namespace ATSP.Runtime.Expand
open Finset Prices Deletion Rank ATSP.Path Scaled Local Network

variable {V : Type*} [DecidableEq V] [Fintype V] {B T : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {τ : ℚ} {H : Node x Y}
    {cap : Local.Port V → ℚ} {t : Tariff V} {p : Plan cap τ}
    {vs : List V} {u v : V} {edge : V → V → ℚ} {l : List V}

theorem shorten (full : ∀ i, i ∈ vs) (hn : ∀ R, 0 ≤ Y R)
    (he : edge = ATSP.Path.toll Y) (h : Route x T u v l) :
    let m := Decision.trim vs x T edge v univ u l
    Route x T u v m ∧ charge (ATSP.Path.toll Y) u m ≤ charge (ATSP.Path.toll Y) u l ∧
    (u :: l).toFinset ⊆ (u :: m).toFinset ∧ m.length ≤ lengthCap (Fintype.card V) := by
  subst edge
  obtain ⟨hr,keep,le,size⟩ :=
    Decision.trim_spec full hn univ (Decision.empty_route h.start) h
  rw [card_univ] at size
  refine ⟨hr,le,fun i hi => List.mem_toFinset.mpr ?_,Nat.le_succ_of_le size⟩
  rcases List.mem_cons.mp (List.mem_toFinset.mp hi) with rfl|hm
  · exact List.mem_cons_self
  exact keep i (mem_univ i) hm

theorem correct (full : ∀ i, i ∈ vs) (hn : ∀ R, 0 ≤ Y R) (he : edge = ATSP.Path.toll Y)
    (d : Direct t p H) (used : Bool) (g : Local.G V) (q r : Local.Port V)
    (hq : 0 < p.arrive q g) (hr : 0 < p.depart r g) (hu : g = swing V → used = true) :
    let u := q.2.2.2
    let v := r.2.2.2
    let m := expand vs x H.zone edge H.i H.j H.l u v (decide (g = t.host used))
    Route x H.zone u v m ∧ charge (ATSP.Path.toll Y) u m ≤
      t.enter u g + t.leave v g + t.central g + t.shift used g ∧
      (g = t.host used → (H.i :: H.l).toFinset ⊆ (u :: m).toFinset) ∧
      m.length ≤ lengthCap (Fintype.card V) := by
  let u := q.2.2.2
  let v := r.2.2.2
  by_cases hg : g = t.host used
  · obtain ⟨i,j,hi,hj,le⟩ := d.connect used g q r hq hr hu hg
    obtain ⟨ha,la⟩ := leg_spec full hn he hi
    obtain ⟨hb,lb⟩ := leg_spec full hn he hj
    have h := ha.append (H.route.append hb)
    obtain ⟨hm,hc,sub,len⟩ := shorten full hn he h
    simp only [expand,decide_eq_true hg,ite_true]
    refine ⟨hm,hc.trans ?_,fun _ => Subset.trans ?_ sub,len⟩
    · rw [ha.walk.charge_append,H.route.walk.charge_append,← add_assoc]
      exact (add_le_add (add_le_add_left la _) lb).trans le
    · intro w hw
      apply List.mem_toFinset.mpr
      rw [← List.cons_append]
      rcases List.mem_cons.mp (List.mem_toFinset.mp hw) with rfl|hw
      · exact List.mem_append_left _ (Cover.Interval.last_mem ha.walk)
      · exact List.mem_append_right _ (List.mem_append_left _ hw)
  · obtain ⟨l,h,le,_⟩ := d.covers used g q r hq hr hu
    obtain ⟨ha,la⟩ := leg_spec full hn he h
    obtain ⟨hm,hc,_,len⟩ := shorten full hn he ha
    simp only [expand,decide_eq_false hg,Bool.false_eq_true,ite_false]
    exact ⟨hm,hc.trans (la.trans le),fun h => False.elim (hg h),len⟩

end ATSP.Runtime.Expand
