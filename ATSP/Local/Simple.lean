/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Frame
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! # The compulsory-only selections

A stopped node can select on either side while avoiding the full
reservation on that side. The selected portions are suffixes, so the
same proof covers arbitrary splitting of the other endpoint.
-/

@[expose] public section
namespace ATSP.Local
open Finset Prices Rank Scale.Ports

variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset V} {x φ : Amount V}
    {τ : ℚ} {cap : Port V → ℚ}

def embed (b l : Bool) (z : Amount V) (q : Port V) :=
  if q.1 = b ∧ q.2.1 = l then z q.2.2 else 0

omit [DecidableEq V] [Fintype V] in
theorem embed_pos {b l : Bool} {z : Amount V} {p : Port V} (h : 0 < embed b l z p) :
    p.1 = b ∧ p.2.1 = l := by
  by_contra hn
  simp [embed,hn] at h

omit [DecidableEq V] in
theorem embed_sum (b l : Bool) (z : Amount V) (f : Port V → ℚ) :
    ∑ p, embed b l z p * f p = ∑ a, z a * f (b,l,a) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,embed]
  cases b <;> cases l <;> simp

omit [DecidableEq V] in
theorem embed_total (b l : Bool) (z : Amount V) :
    ∑ p, embed b l z p = ∑ a, z a := by
  simpa only [mul_one] using embed_sum b l z (fun _ => 1)

omit [Fintype V] [DecidableEq V] in
theorem embed_nn (b l : Bool) {z : Amount V} (hz : ∀ a, 0 ≤ z a) (p : Port V) :
    0 ≤ embed b l z p := ite_nonneg (hz _) le_rfl

omit [DecidableEq V] in
theorem embed_law (b l : Bool) {z : Amount V} (hz : Probability z) :
    Probability (embed b l z) := ⟨embed_nn b l hz.nn,(embed_total b l z).trans hz.total⟩

def single (z : Port V → ℚ) : Frame V := ⟨z,z,0,0,fun _ _ => 0⟩

omit [DecidableEq V] in
theorem single_fit {z : Port V → ℚ} (h : Selection cap τ z) : (single z).Fits cap τ := by
  have hn : 0 ≤ τ := (sum_nonneg fun p _ => (h.range p).1).trans_eq h.mass
  exact ⟨fun p => ⟨(h.range p).1,(h.range p).1,le_rfl,le_rfl⟩,
    fun _ _ => le_rfl,fun _ _ => hn,fun p => by simpa [Frame.head,single] using (h.range p).2,
    fun _ => rfl,h.mass,h.mass,rfl,by simpa [single] using hn⟩

omit [DecidableEq V] in
theorem single_select (b l : Bool) {z : Amount V} (nn : ∀ q, 0 ≤ cap q)
    (hz : Selection (fun a => cap (b,l,a)) τ z) : Selection cap τ (embed b l z) := by
  refine ⟨fun p => ⟨embed_nn b l (fun a => (hz.range a).1) _,?_⟩,(embed_total b l z).trans hz.mass⟩
  rcases p with ⟨c,d,a⟩
  by_cases eq : c = b ∧ d = l
  · obtain ⟨rfl,rfl⟩ := eq
    simpa [embed] using (hz.range a).2
  · simpa [embed,eq] using nn (c,d,a)

def onlyPlan (b l : Bool) {z : Amount V} (nn : ∀ q, 0 ≤ cap q)
    (hz : Selection (fun a => cap (b,l,a)) τ z) : Plan cap τ :=
  (single (embed b l z)).compile (single_fit (single_select b l nn hz))

theorem onlyPlan_selected (b l : Bool) {z : Amount V} (nn : ∀ q, 0 ≤ cap q)
    (hz : Selection (fun a => cap (b,l,a)) τ z) (q : Port V) :
    (onlyPlan b l nn hz).selected q = embed b l z q := by
  exact ((single (embed b l z)).arrive_eq q).trans (by simp [single,Frame.head])

theorem onlyPlan_only (b l : Bool) {z : Amount V} (nn : ∀ q, 0 ≤ cap q)
    (hz : Selection (fun a => cap (b,l,a)) τ z) : (onlyPlan b l nn hz).Only b l := by
  refine ⟨?_,fun q h => embed_pos ((onlyPlan_selected b l nn hz q) ▸ h)⟩
  rintro p (a|⟨q,r⟩) hp
  · rcases a with _|(_|_)
    · rfl
    · exact False.elim (lt_irrefl _ hp)
    · exact False.elim (lt_irrefl _ hp)
  · simp [onlyPlan,Frame.compile,Frame.arrive,single] at hp

/-- A reservation may be anywhere on the same side of an ancestor.
Removing it can lose at most the sum of its masses. -/
theorem stopped_plan (hx : TourFeasible x) (ht : T.Nonempty) (hp : T ≠ univ) (b : Bool)
    (reserve : Amount V) (hr : ∀ a, 0 ≤ reserve a) (hrx : ∀ a, reserve a ≤ x (if b then a else a.swap))
    (hm : ∑ a, reserve a ≤ 1 - τ) (hτ : 0 < τ) :
    ∃ p : Plan (capacity x 0 T) τ, p.Only b false ∧
      ∀ a, p.selected (b,false,a) + reserve a ≤ x (if b then a else a.swap) := by
  let c (a : V × V) := capacity x 0 T (b,false,a)
  let r (a) := max 0 (c a - reserve a)
  have hc : 1 ≤ ∑ a, c a := by
    simp only [c,unmarked]
    exact total_ge hx ht hp b
  have le : τ ≤ ∑ a, r a := by
    apply le_trans _ (sum_le_sum (s := univ) (fun a _ => le_max_right (0:ℚ) (c a - reserve a)))
    rw [sum_sub_distrib]
    linarith
  obtain ⟨z,hz,_⟩ := exists_best r (fun _ => 0) (fun _ => le_max_left _ _) hτ le
  have nn := capacity_nn (φ := (0 : Amount V)) (fun _ => le_rfl) hx.nonneg T
  have hs : Selection c τ z := ⟨fun a => ⟨(hz.range a).1,(hz.range a).2.trans
    (max_le (nn _) (sub_le_self _ (hr a)))⟩,hz.mass⟩
  refine ⟨onlyPlan b false nn hs,onlyPlan_only b false nn hs,?_⟩
  intro a
  rw [onlyPlan_selected]
  simp only [embed,and_self,ite_true]
  apply (add_le_add_left (hz.range a).2 _).trans
  rw [← le_sub_iff_add_le]
  apply max_le (sub_nonneg.mpr (hrx a))
  refine sub_le_sub ?_ le_rfl
  unfold c
  rw [unmarked]
  change x (if b then a else a.swap) * enters T a ≤ _
  by_cases mem : a.2 ∈ T ∧ a.1 ∉ T
  · simp [enters,mem]
  · simpa only [enters,ite_eq_right mem,mul_zero] using hx.nonneg (if b then a else a.swap)

end ATSP.Local
