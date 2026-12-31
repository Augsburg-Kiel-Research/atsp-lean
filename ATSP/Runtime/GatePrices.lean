/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Diameter
public import ATSP.Local.Offer
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Exact prices for the three gate arrangements

Compute the diameter and the largest combined cost of the two arms
by scanning ordered pairs. All amounts are in the original price units,
including when the diameter is zero.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Gate
open Finset Prices Deletion Rank ATSP.Path Scaled Local

variable {V : Type*} [DecidableEq V] [Fintype V] {B T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {σ τ L W U : ℚ} {H : Node x Y}
    {edge : V → V → ℚ} {vs : List V}

def maximum (vs : List V) (T : Finset V) (c : V × V → ℚ) :=
  ((Paths.choose (fun p => -c p) (Paths.pairs vs T)).map c).getD 0

omit [Fintype V] in
theorem max_spec (full : ∀ i, i ∈ vs) (ne : T.Nonempty) (c : V × V → ℚ) :
    (∃ i ∈ T, ∃ j ∈ T, c (i,j) = maximum vs T c) ∧
    ∀ i ∈ T, ∀ j ∈ T, c (i,j) ≤ maximum vs T c := by
  obtain ⟨i,hi⟩ := ne
  obtain ⟨⟨a,b⟩,eq,_⟩ := Paths.best (fun p => -c p) ((Paths.pairs_mem full).mpr ⟨hi,hi⟩)
  obtain ⟨ha,hb⟩ := (Paths.pairs_mem full).mp (Paths.valid _ eq)
  simp only [maximum,eq,Option.map_some,Option.getD_some]
  refine ⟨⟨a,ha,b,hb,rfl⟩,fun u hu v hv => ?_⟩
  obtain ⟨p,hp,le⟩ := Paths.best (fun p => -c p) ((Paths.pairs_mem full).mpr ⟨hu,hv⟩)
  rw [Option.some.inj (hp.symm.trans eq)] at le
  exact neg_le_neg_iff.mp le

structure Data (V : Type*) where
  d : V → V → ℚ
  diam : ℚ
  arms : ℚ
  cost : ℚ

def data (vs : List V) (edge : V → V → ℚ) (H : Node x Y) : Data V :=
  let d := Paths.dist vs x H.zone edge
  ⟨fun i j => d (i,j),maximum vs H.zone d,
    maximum vs H.zone (fun p => d (p.1,H.i) + d (H.j,p.2)),Network.charge edge H.i H.l⟩

structure Valid (H : Node x Y) (z : Data V) : Prop where
  walk : z.cost = H.W
  travel : ∀ u ∈ H.zone, ∀ v ∈ H.zone, ∃ l, Route x H.zone u v l ∧
    Network.charge (ATSP.Path.toll Y) u l = z.d u v
  least : ∀ u v l, Route x H.zone u v l → z.d u v ≤ Network.charge (ATSP.Path.toll Y) u l
  bound : ∀ u ∈ H.zone, ∀ v ∈ H.zone, z.d u v ≤ z.diam
  attains : ∃ u ∈ H.zone, ∃ v ∈ H.zone, z.d u v = z.diam
  both : ∀ u ∈ H.zone, ∀ v ∈ H.zone, z.d u H.i + z.d H.j v ≤ z.arms
  pair : ∃ u ∈ H.zone, ∃ v ∈ H.zone, z.d u H.i + z.d H.j v = z.arms

theorem data_spec (full : ∀ u, u ∈ vs) (hn : ∀ S, 0 ≤ Y S) (he : edge = ATSP.Path.toll Y)
    (H : Node x Y) : Valid H (data vs edge H) := by
  subst edge
  let d := Paths.dist vs x H.zone (ATSP.Path.toll Y)
  have a := max_spec full H.block.inhabited d
  have b := max_spec full H.block.inhabited (fun p => d (p.1,H.i) + d (H.j,p.2))
  exact ⟨rfl,fun _ hu _ hv => (Paths.dist_spec full hn H.block.strong hu hv).1,
    fun _ _ _ l => (Paths.dist_spec full hn H.block.strong l.start l.stop).2 _ l,
    a.2,a.1,b.2,b.1⟩

variable {z : Data V}

def special (z : Data V) (i j : V) (m : Bool) : Tariff V :=
  ⟨fun v g => if g = Sum.inl (if m then some true else none) then z.d v i else 0,
   fun v g => if g = Sum.inl (if m then some true else none) then z.d j v else 0,
   fun g => match g with
     | .inl none => z.cost + if m then z.arms else 0
     | .inl (some true) => z.diam - z.arms
     | .inl (some false) => 0
     | .inr (p,q) => z.d p.2.2.2 q.2.2.2,
   m,z.cost+z.arms-z.diam⟩

def menu (z : Data V) (i j : V) : Option Bool → Tariff V
  | none => (Rates.flat z.cost z.diam).tariff false 0
  | some m => special z i j m

def Empty {cap : Port V → ℚ} (p : Plan cap τ) (k : Option Bool) :=
  k = some false → p.load (swing V) = 0

theorem Valid.flat (h : Valid H z) (p : Plan (capacity x φ H.zone) τ) :
    (menu z H.i H.j none).Covers p H := by
  intro used g q r hq hr _
  obtain ⟨a,b⟩ := p.sites q r g hq hr
  by_cases hg : g = core V
  · subst g
    obtain ⟨i,hi,wi⟩ := h.travel _ a _ H.route.start
    obtain ⟨j,hj,wj⟩ := h.travel _ H.route.stop _ b
    obtain ⟨l,hl,cost,vis⟩ := host_route H hi hj
    refine ⟨l,hl,?_,fun _ => vis⟩
    simp only [menu,Rates.tariff,Rates.flat,Tariff.shift,core,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    linarith only [h.walk,cost,wi,wj,h.bound _ a _ H.route.start,h.bound _ H.route.stop _ b]
  obtain ⟨l,hl,cost⟩ := h.travel _ a _ b
  refine ⟨l,hl,?_,fun he => False.elim (hg he)⟩
  rcases g with (_|v)|p0
  · exact False.elim (hg rfl)
  all_goals simpa [menu,Rates.tariff,Rates.flat,Tariff.shift] using cost.trans_le (h.bound _ a _ b)

theorem Valid.covers (h : Valid H z) (p : Plan (capacity x φ H.zone) τ) {k : Option Bool}
    (off : Empty p k) : (menu z H.i H.j k).Covers p H := by
  rcases k with _|move
  · exact h.flat p
  intro used g q r hq hr swing_used
  obtain ⟨a,b⟩ := p.sites q r g hq hr
  obtain ⟨l,hl,cost⟩ := h.travel _ a _ b
  obtain ⟨i,hi,wi⟩ := h.travel _ a _ H.route.start
  obtain ⟨j,hj,wj⟩ := h.travel _ H.route.stop _ b
  obtain ⟨w,hm,eq,vis⟩ := host_route H hi hj
  rcases g with (_|(_|_))|⟨u,v⟩
  · cases move
    · refine ⟨w,hm,?_,fun _ => vis⟩
      simp [menu,special,Tariff.shift]
      linarith only [eq,wi,wj,h.walk]
    cases used
    · refine ⟨w,hm,?_,fun _ => vis⟩
      simp [menu,special,Tariff.shift]
      linarith only [eq,wi,wj,h.walk,h.both _ a _ b]
    · refine ⟨l,hl,?_,by simp [menu,special,Tariff.host,swing]⟩
      simp [menu,special,Tariff.shift,swing,core]
      linarith only [cost,h.walk,h.bound _ a _ b]
  · exact False.elim (((p.unused q).1).not_gt hq)
  · obtain rfl := swing_used rfl
    cases move
    · have le : p.arrive q (swing V) ≤ p.load (swing V) :=
        single_le_sum (f := fun a => p.arrive a (swing V))
          (fun a _ => p.arrive_nn _ _) (mem_univ q)
      exact False.elim (hq.not_ge (le.trans_eq (off rfl)))
    · refine ⟨w,hm,?_,fun _ => vis⟩
      simp [menu,special,Tariff.shift,swing,core]
      linarith only [eq,wi,wj,h.walk]
  · obtain rfl := p.fixed_in _ _ _ hq
    obtain rfl := p.fixed_out _ _ _ hr
    refine ⟨l,hl,?_,?_⟩
    · simpa [menu,special,Tariff.shift,swing,core] using cost.le
    · simp [menu,special,Tariff.host,swing,core]
      split <;> simp

end ATSP.Runtime.Gate
