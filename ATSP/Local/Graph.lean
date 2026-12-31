/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Block
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Constructing the local instance from a positive-diameter deletion block -/

@[expose] public section
namespace ATSP.Local
open Finset ATSP.Path Prices Deletion Rank
open ATSP.Certificate.Tour

variable {V : Type*} [DecidableEq V] [Fintype V] {T B S : Finset V} {x φ : Amount V}
    {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V} {L : ℚ} {i j : V} {s : Scales.Row}

theorem internal_minimum (strong : Strong x T) (hy : ∀ R, 0 ≤ Y R) (u v : T) :
    ∃ l, Route x T u v l ∧ ∀ m, Route x T u v m →
      Network.charge (ATSP.Path.toll Y) u l ≤ Network.charge (ATSP.Path.toll Y) u m := by
  classical
  obtain ⟨D,hD,grid⟩ := common_grid (toll_nonneg hy)
  let P (k : ℕ) := ∃ l, Route x T u v l ∧ D * Network.charge (ATSP.Path.toll Y) u l = k
  have hp : ∃ k, P k := by
    obtain ⟨l,hl⟩ := route_of_reach u.property (strong _ u.property _ v.property)
    obtain ⟨k,hk⟩ := grid u l
    exact ⟨k,l,hl,hk⟩
  obtain ⟨l,hl,hk⟩ := Nat.find_spec hp
  refine ⟨l,hl,fun m hm => ?_⟩
  obtain ⟨r,hr⟩ := grid u m
  apply (mul_le_mul_iff_right₀ hD).mp
  rw [hk,hr]
  exact Nat.cast_le.mpr (Nat.find_min' hp (m := r) ⟨m,hm,hr⟩)

theorem geometry (ht : Block x Y S T) (h : System 0 (arcCost c) x Y π)
    (hx : TourFeasible x) (proper : T ≠ univ) (hi : i ∈ T) (hj : j ∈ T)
    (hd : Diameter x Y T i j L) (hl : 0 < L) :
    ∃ G : Table.Geometry T, Instance x T (localPrice Y S T L) G.length ∧
      ∀ u v : T, ∃ l, Route x T u v l ∧
        Network.charge (ATSP.Path.toll Y) u l = L * G.length u v := by
  classical
  let : Nonempty T := ⟨⟨i,hi⟩⟩
  choose p hp hmin using internal_minimum ht.strong h.nonneg
  let d (u v : T) := Network.charge (ATSP.Path.toll Y) u (p u v) / L
  have range (u v : T) : 0 ≤ d u v ∧ d u v ≤ 1 := by
    obtain ⟨r,hr,le⟩ := hd.bounded _ u.property _ v.property
    exact ⟨div_nonneg (charge_nonneg (toll_nonneg h.nonneg) _ _) hl.le,
      (div_le_one hl).mpr ((hmin u v r hr).trans le)⟩
  obtain ⟨G,eq⟩ := Table.Geometry.exists_of_normalized d range
  obtain ⟨hs,tight⟩ := local_shores h S T
  refine ⟨G,?_,?_⟩
  · rw [eq]
    refine ⟨hx,proper,hs,fun R hr => (mem_price hr).2.1,tight,local_nonneg h.nonneg hl.le,
      ht.strong,⟨fun u v => (range u v).1,fun u v => (range u v).2,?_,?_⟩⟩
    · let u : T := ⟨i,hi⟩
      let v : T := ⟨j,hj⟩
      exact ⟨u,v,le_antisymm (range u v).2 ((one_le_div hl).mpr (hd.attained _ (hp u v)))⟩
    · intro u v l hh
      rw [restrict_fare ht h hh]
      exact div_le_div_of_nonneg_right (hmin _ _ _ hh) hl.le
  · intro u v
    exact ⟨_,hp u v,by rw [eq]; exact (mul_div_cancel₀ _ hl.ne').symm⟩

/-- All potential labels can be kept, assigning zero to a non-port.
No renumbering or density assumption on the support is needed. -/
theorem arc_labels (hx : TourFeasible x) (ht : T.Nonempty) (proper : T ≠ univ)
    (hn : ∀ e, 0 ≤ φ e) (hle : ∀ e, φ e ≤ x e)
    (large : 27/100 ≤ incoming φ T) (small : incoming φ T ≤ Table.rate s.e) :
    ∃ L : Table.Labels (V × V) T s, Nonempty (Labels x T L.loc L.total) ∧
      L.mass = incoming φ T ∧
      (∀ e, L.lo e = φ e * enters T e) ∧ (∀ e, L.up e = (x e - φ e) * enters T e) ∧
      ∀ e, e.2 ∈ T → (L.loc e).val = e.2 := by
  obtain ⟨i,hi⟩ := ht
  let site (e : V × V) : T := if he : e.2 ∈ T then ⟨e.2,he⟩ else ⟨i,hi⟩
  let lo (e) := φ e * enters T e
  let up (e) := (x e - φ e) * enters T e
  have nn (e) : 0 ≤ enters T e := by unfold enters; split <;> simp
  have add (e) : up e + lo e = x e * enters T e := by unfold up lo; ring
  have unit : 1 ≤ ∑ e, (up e + lo e) := by
    simp only [add,incoming_eq]
    exact hx.cut T ⟨i,hi⟩ proper
  let L : Table.Labels (V × V) T s :=
    ⟨site,up,lo,fun e => mul_nonneg (sub_nonneg.mpr (hle e)) (nn e),
      fun e => mul_nonneg (hn e) (nn e),unit,large.trans_eq (incoming_eq φ T).symm,
      (incoming_eq φ T).le.trans small⟩
  refine ⟨L,⟨⟨id,?_,?_⟩⟩,incoming_eq φ T,fun _ => rfl,fun _ => rfl,?_⟩
  · intro e _ he _
    change (site e).val = _
    unfold site
    rw [dite_eq_left he]
  · intro e
    rw [sum_eq_single e]
    · change (if e.1 ∉ T ∧ e.2 ∈ T ∧ e = e then x e else 0) ≤ up e + lo e
      rw [add]
      by_cases h₁ : e.1 ∈ T <;> by_cases h₂ : e.2 ∈ T <;> simp [enters,h₁,h₂]
    · intro j _ hj
      exact ite_eq_right (fun h => hj h.2.2)
    · simp
  · intro e he
    change (site e).val = _
    unfold site
    rw [dite_eq_left he]

end ATSP.Local
