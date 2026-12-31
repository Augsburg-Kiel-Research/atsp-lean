/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Cover.Intervals
public import ATSP.Cover.Seed
public import ATSP.Cover.Small
public import ATSP.LP.Optima
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Interval routes and their exact tolls

All positively priced shores are laminar and strongly connected in the
support. Apply the interval construction to them and to all singletons.
Telescoping the vertex potentials identifies the original cost of any closed
concatenation with its total interval toll.
-/

@[expose] public section
namespace ATSP.Cover.Interval

open Finset Path Network Marks
variable {V : Type*} [DecidableEq V] [Fintype V] {x : Amount V}
    {B : Finset V} {Y : Prices.Shore B → ℚ} {π : V → ℚ}
    {c : DirectedMetric V} {s t : V} {l : List V}

theorem reachable (hx : TourFeasible x) (u v : V) :
    Relation.ReflTransGen (fun i j => 0 < x (i,j)) u v := by
  classical
  by_contra hn
  let A (i j : V) := 0 < x (i,j)
  let S := univ.filter (fun z => ¬Relation.ReflTransGen A u z)
  have hv : v ∈ S := mem_filter.mpr ⟨mem_univ _,hn⟩
  have hu : u ∉ S := fun h => (mem_filter.mp h).2 .refl
  have hpos := hx.cut S ⟨v,hv⟩ (fun e => hu (e.symm ▸ mem_univ u))
  have hz : incoming x S ≤ 0 := by
    refine sum_nonpos fun i hi => sum_nonpos fun j hj => le_of_not_gt fun he => ?_
    have reach : Relation.ReflTransGen A u j := by
      by_contra hm
      exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,hm⟩)
    exact (mem_filter.mp hi).2 (reach.tail he)
  exact zero_lt_one.not_ge (hpos.trans hz)

/-- Supplement the family by all singletons, including those of zero price. -/
def family (Y : Prices.Shore B → ℚ) : Finset (Finset V) :=
  ((univ.filter fun R => 0 < Y R).image Subtype.val) ∪
    (univ.image fun v : V => ({v} : Finset V))

theorem mem_family {R : Finset V} : R ∈ family Y ↔
    (∃ S : Prices.Shore B, 0 < Y S ∧ S.val = R) ∨ ∃ v, ({v} : Finset V) = R := by
  simp [family]

private theorem laminar (h : Prices.System 0 (Prices.arcCost c) x Y π) :
    ∀ S ∈ family Y, ∀ T ∈ family Y, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S := by
  intro S hs T ht
  rcases mem_family.mp hs with ⟨s,hpos,rfl⟩ | ⟨s,rfl⟩
  · rcases mem_family.mp ht with ⟨t,hpos',rfl⟩ | ⟨t,rfl⟩
    · exact h.laminar _ _ hpos hpos'
    · by_cases hm : t ∈ s.val
      · exact .inr (.inr (singleton_subset_iff.mpr hm))
      · exact .inl (disjoint_singleton_right.mpr hm)
  · by_cases hm : s ∈ T
    · exact .inr (.inl (singleton_subset_iff.mpr hm))
    · exact .inl (disjoint_singleton_left.mpr hm)

private theorem strong (h : Prices.System 0 (Prices.arcCost c) x Y π) :
    ∀ S ∈ family Y, Prices.Strong x S := by
  intro S hs
  rcases mem_family.mp hs with ⟨s,hpos,rfl⟩ | ⟨s,rfl⟩
  · exact h.strong _ hpos
  · intro u hu v hv
    rw [mem_singleton.mp hu, mem_singleton.mp hv]

/-- Available visit sets, with a witnessing support walk. -/
def Route (x : Amount V) (Y : Prices.Shore B → ℚ) (u v : V) (X : Finset V) : Prop :=
  ∃ l, SupportWalk x u v l ∧ (∀ R ∈ family Y, Valid R u l) ∧ (u :: l).toFinset = X

theorem paths (hx : TourFeasible x) (h : Prices.System 0 (Prices.arcCost c) x Y π) :
    ∃ H : Paths V, H.route = Route x Y := by
  refine ⟨⟨Route x Y, ?_, ?_, ?_⟩, rfl⟩
  · intro u v _
    obtain ⟨l,hl,hv⟩ := exists_valid (family Y) (laminar h) (strong h)
      (exists_supportWalk (reachable hx u v))
    exact ⟨_,l,hl,hv,rfl⟩
  · rintro u v _ ⟨l,hl,_,rfl⟩
    exact ⟨List.mem_toFinset.mpr List.mem_cons_self, List.mem_toFinset.mpr (last_mem hl)⟩
  · rintro u v w _ ⟨l,hl,hv,rfl⟩ hw huw hvw
    obtain ⟨a,b,rfl,ha,hb⟩ := split_walk hl (List.mem_toFinset.mp hw)
    refine ⟨_,_, ⟨a,ha,fun R hr => ((hv R hr).split ha).1,rfl⟩,
      ⟨b,hb,fun R hr => ((hv R hr).split ha).2,rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro z hz
      apply List.mem_toFinset.mpr
      rw [← List.cons_append]
      exact List.mem_append_left _ (List.mem_toFinset.mp hz)
    · intro z hz
      apply List.mem_toFinset.mpr
      rw [← List.cons_append]
      rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with rfl | hz
      · exact List.mem_append_left _ (last_mem ha)
      · exact List.mem_append_right _ hz
    · exact fun hz => exclusive ha (hv _ (mem_family.mpr (.inr ⟨v,rfl⟩)))
        hvw.symm (List.mem_toFinset.mp hz) (last_mem hb)
    · exact fun hz => exclusive ha (hv _ (mem_family.mpr (.inr ⟨u,rfl⟩)))
        huw.symm List.mem_cons_self (List.mem_toFinset.mp hz)

omit [Fintype V] in
theorem toll_eq {R : Finset V} (hv : Valid R s l) (y : ℚ) :
    toll R y s (s :: l).toFinset = y * (entries R s l : ℚ) := by
  rw [Valid,flag] at hv
  by_cases hs : s ∈ R
  · rw [ite_eq_left hs] at hv
    have hz : entries R s l = 0 := by omega
    simp [toll,hs,hz]
  rw [ite_eq_right hs] at hv
  rw [toll, ite_eq_right hs, met]
  split
  · next hd =>
    have hz := unseen (R := R) (s := s) (l := l)
      fun i hi => disjoint_left.mp hd.symm (List.mem_toFinset.mpr hi)
    simp [hz]
  · next hn =>
    obtain ⟨u,hu,hm⟩ := not_disjoint_iff.mp hn
    have hpos := seen (List.mem_toFinset.mp hm) hu
    rw [flag,ite_eq_right hs] at hpos
    have he : entries R s l = 1 := by omega
    simp [he]

theorem accounting (h : Prices.System 0 (Prices.arcCost c) x Y π)
    (hl : SupportWalk x s t l) :
    charge c.cost s l = (∑ R, Y R * entries R.val s l) + (π s - π t) := by
  induction l generalizing s with
  | nil =>
    have he : s = t := hl.2
    simp [entries, charge, he]
  | cons u l ih =>
    obtain ⟨hsu,hchain⟩ := List.isChain_cons_cons.mp hl.1
    have he := h.cost (s,u) hsu
    change (∑ R, Y R * Prices.enters R.val (s,u)) + (π s - π u) = c.cost s u at he
    have hstep (R : Finset V) :
        (entries R s (u :: l) : ℚ) = Prices.enters R (s,u) + entries R u l := by
      simp [entries, Prices.enters]
    rw [charge, ← he, ih (s := u) ⟨hchain,hl.2⟩]
    simp only [hstep, mul_add, sum_add_distrib]
    linarith

omit [Fintype V] in
private theorem append_visits (hl : SupportWalk x s t l) (m : List V) :
    (s :: (l ++ m)).toFinset = (s :: l).toFinset ∪ (t :: m).toFinset := by
  ext v
  rw [← List.cons_append, List.mem_toFinset, List.mem_append, mem_union, List.mem_toFinset,
      List.mem_toFinset, List.mem_cons (a := v) (b := t)]
  have he : v = t → v ∈ s :: l := fun hv => hv.symm ▸ last_mem hl
  tauto

/-- Singletons and the absence of support loops force a simple path. -/
theorem nodup (hx : TourFeasible x) (h : SupportWalk x s t l)
    (hv : ∀ R ∈ family Y, Valid R s l) : (s :: l).Nodup := by
  induction l generalizing s with
  | nil => simp
  | cons u l ih =>
    obtain ⟨he, ht⟩ := List.isChain_cons_cons.mp h.1
    have hu : u ≠ s := fun eq => he.ne (by rw [eq,hx.diag])
    have single : SupportWalk x s u [u] := by simp [SupportWalk,finish,he]
    have tail (R : Finset V) (hr : R ∈ family Y) : Valid R u l :=
      (Valid.split (m := l) single (hv R hr)).2
    exact List.nodup_cons.mpr ⟨fun hmem =>
      exclusive (m := l) single (hv _ (mem_family.mpr (.inr ⟨s,rfl⟩))) hu
        List.mem_cons_self hmem, ih (s := u) ⟨ht,h.2⟩ tail⟩

theorem realize (hx : TourFeasible x) (h : Prices.System 0 (Prices.arcCost c) x Y π)
    {X : Finset V} (hr : Route x Y s t X) :
    ∃ l, SupportWalk x s t l ∧ (s :: l).toFinset = X ∧
      charge c.cost s l = pathToll Subtype.val Y s X + (π s - π t) ∧
      l.length < Fintype.card V := by
  obtain ⟨l,hl,hv,rfl⟩ := hr
  have bound := card_le_univ (s :: l).toFinset
  rw [List.toFinset_card_of_nodup (nodup hx hl hv), List.length_cons] at bound
  refine ⟨l,hl,rfl,?_,bound⟩
  rw [accounting h hl, pathToll]
  congr 1
  refine sum_congr rfl fun R _ => ?_
  rcases (h.nonneg R).eq_or_lt with hz | hp
  · simp [← hz, toll, met]
  · exact (toll_eq (hv _ (mem_family.mpr (.inl ⟨R,hp,rfl⟩))) _).symm

theorem realize_seed (hx' : TourFeasible x) (h : Prices.System 0 (Prices.arcCost c) x Y π)
    {H : Paths V} (hH : H.route = Route x Y) {X : Finset V} {W : ℚ}
    (hs : Seed H Subtype.val Y X W) :
    ∃ s l, SupportWalk x s s l ∧ (s :: l).toFinset = X ∧ charge c.cost s l = W ∧
      l.length ≤ 3 * Fintype.card V := by
  cases hs with
  | pair hx hw =>
    rw [hH] at hx hw
    obtain ⟨a,ha,ea,ca,na⟩ := realize hx' h hx
    obtain ⟨b,hb,eb,cb,nb⟩ := realize hx' h hw
    refine ⟨_, _, ha.append hb, ?_, ?_, ?_⟩
    · rw [append_visits ha, ea, eb]
    · rw [ha.charge_append, ca, cb]
      linarith
    · rw [List.length_append]
      omega
  | triple hx hw hz =>
    rw [hH] at hx hw hz
    obtain ⟨a,ha,ea,ca,na⟩ := realize hx' h hx
    obtain ⟨b,hb,eb,cb,nb⟩ := realize hx' h hw
    obtain ⟨d,hd,ed,cd,nd⟩ := realize hx' h hz
    refine ⟨_, _, (ha.append hb).append hd, ?_, ?_, ?_⟩
    · rw [append_visits (ha.append hb), append_visits ha, ea, eb, ed]
    · rw [(ha.append hb).charge_append, ha.charge_append, ca,cb,cd]
      linarith
    · simp only [List.length_append]
      omega

/-- Equation (23) for an actual closed support walk at an optimum. -/
theorem supported_seed (hx : TourFeasible x) (h : Prices.System 0 (Prices.arcCost c) x Y π)
    (hn : 14 ≤ Fintype.card V) :
    ∃ s l, SupportWalk x s s l ∧ l.length ≤ 3 * Fintype.card V ∧
      saving (Fintype.card V) (∑ R, Y R) ≤
        3585 / 1000 * covered Subtype.val Y (s :: l).toFinset - charge c.cost s l := by
  obtain ⟨H,hH⟩ := paths hx h
  obtain ⟨S,W,seed,hs⟩ := seed_saving H (fun R => R.property.1) h.nonneg hn
  obtain ⟨s,l,hl,rfl,rfl,len⟩ := realize_seed hx h hH seed
  exact ⟨s,l,hl,len,hs⟩


/-- Existence of an optimum, its price system and a bounded-length closed
support walk satisfying (23), with no choice of paths or prices as input. -/
theorem priced_seed (c : DirectedMetric V) (r : V) (hn : 14 ≤ Fintype.card V) :
    ∃ (x : Amount V) (Y : Prices.Shore {r} → ℚ) (π : V → ℚ) (s : V) (l : List V),
      TourFeasible x ∧ (∀ u, TourFeasible u → price c.cost x ≤ price c.cost u) ∧
      Prices.System 0 (Prices.arcCost c) x Y π ∧ ∑ R, Y R = price c.cost x ∧
      SupportWalk x s s l ∧ l.length ≤ 3 * Fintype.card V ∧
      saving (Fintype.card V) (price c.cost x) ≤
        3585 / 1000 * covered Subtype.val Y (s :: l).toFinset - charge c.cost s l := by
  obtain ⟨x,hx,opt,Y,π,sys,total⟩ := Prices.tour c r
  obtain ⟨s,l,hl,len,hs⟩ := supported_seed hx sys hn
  rw [total] at hs
  exact ⟨x,Y,π,s,l,hx,opt,sys,total,hl,len,hs⟩

open Cslib.Algorithms.Lean.TSP

/-- Sufficient form of (22). No internal circulation has to be removed for
the finite-size conclusion. The numerical allowance leaves room for 4ε₀. -/
def SeedEstimate (c : DirectedMetric V) (r : V) : Prop :=
  ∀ (x : Amount V) (Y : Prices.Shore {r} → ℚ) (π : V → ℚ) (s : V) (l : List V),
    TourFeasible x → (∀ u, TourFeasible u → price c.cost x ≤ price c.cost u) →
    Prices.System 0 (Prices.arcCost c) x Y π → ∑ R, Y R = price c.cost x →
    SupportWalk x s s l → l.length ≤ 3 * Fintype.card V →
    ∃ xs, Hamiltonian r r xs ∧ walkCost c.cost r xs r ≤
      charge c.cost s l + 207907096 / 100000000 * price c.cost x +
      (3585 / 1000 + 4 / 100000000) * (price c.cost x - covered Subtype.val Y (s :: l).toFinset)

/-- The finite-size part of Theorem 1 reduces to a seeded rounding guarantee
only for the instances where the logarithmic coefficient is larger. -/
theorem of_seed_estimate (c : DirectedMetric V) (r : V) (hn : 2 ≤ Fintype.card V)
    (build : 64 ≤ Fintype.card V → SeedEstimate c r) :
    ∃ xs, Guarantee c r xs (coefficient (Fintype.card V)) := by
  rcases lt_or_ge (Fintype.card V) 64 with hs | hs
  · exact through_63_tour c r hn hs
  rw [from_64 hs]
  obtain ⟨x,Y,π,s,l,hx,opt,sys,total,hl,len,save⟩ := priced_seed c r (by omega)
  obtain ⟨xs,ham,cost⟩ := build hs x Y π s l hx opt sys total hl len
  have ha := covered_nonneg sys.nonneg (fun R => R.val) (s :: l).toFinset
  have pos : 0 ≤ improved (Fintype.card V) := by
    have h : (64 : ℚ) ≤ Fintype.card V := by exact_mod_cast hs
    unfold improved
    rw [sub_nonneg, div_le_iff₀ (by linarith : 0 < (Fintype.card V : ℚ))]
    linarith
  refine ⟨xs, ham, fun u hu => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (opt u hu) pos)
  unfold saving at save
  unfold improved
  linarith only [ha, save, cost]

end ATSP.Cover.Interval
