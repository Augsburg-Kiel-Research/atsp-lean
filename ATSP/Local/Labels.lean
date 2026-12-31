/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Candidates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # From labelled arm savings to a pivot side -/

@[expose] public section
namespace ATSP.Local
open Finset ATSP.Path Scale.Ports Certificate.Tour Rank

variable {V I : Type*} [DecidableEq V] [Fintype V] [Fintype I] [DecidableEq I]
    {T : Finset V} {x : Amount V} {P : Bundle V}
    {A : Finset (Finset V)} {Y : A → ℚ} {a F C : ℚ} {d : T → T → ℚ}
    {v : T} {site : I → T} {cap f : I → ℚ}

/-- Several original arcs may map to the same label, provided they have
the same inner location and the capacity dominates their total amount.
For output labels use the reversed amounts. -/
structure Labels (x : Amount V) (T : Finset V) (site : I → T) (cap : I → ℚ) where
  name : V × V → I
  location : ∀ e, e.1 ∉ T → e.2 ∈ T → 0 < x e → (site (name e)).val = e.2
  fits : ∀ i, ∑ e, (if e.1 ∉ T ∧ e.2 ∈ T ∧ name e = i then x e else 0) ≤ cap i

def Labels.collect (u : Labels x T site cap) (P : Bundle V) (z : Fin P.n → ℚ) (i : I) :=
  ∑ j, if u.name (P.row j).label = i then z j else 0

namespace Labels
variable (u : Labels x T site cap) (valid : Valid x T v.val A P)

omit [Fintype I] in
theorem collect_load (i : I) :
    u.collect P P.weight i = ∑ e, if u.name e = i then P.load e else 0 := by
  simp only [collect,Bundle.load,ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (P.row j).label]
  · rw [ite_eq_left rfl]
  · intro e _ hn
    simp [Ne.symm hn]
  · simp

include valid in
omit [Fintype I] in
theorem collect_le (i : I) : u.collect P P.weight i ≤ cap i := by
  rw [u.collect_load]
  refine le_trans (sum_le_sum (fun e _ => ?_)) (u.fits i)
  by_cases hn : u.name e = i
  swap
  · simp [hn]
  rw [ite_eq_left hn]
  by_cases hc : e.1 ∉ T ∧ e.2 ∈ T
  · rw [ite_eq_left ⟨hc.1,hc.2,hn⟩]
    exact valid.port _
  have no (j) : (P.row j).label ≠ e :=
    fun he => hc (he ▸ (show (P.row j).label.1 ∉ T ∧ (P.row j).label.2 ∈ T from
      ⟨(valid.inward j).exterior,(valid.inward j).inside.start⟩))
  rw [ite_eq_right (fun he => hc ⟨he.1,he.2.1⟩)]
  simp [Bundle.load,no]

include valid in
theorem selection {γ : ℚ} {z : Fin P.n → ℚ} (hz : Selection P.weight γ z) :
    Selection cap γ (u.collect P z) := by
  refine ⟨fun i => ⟨?_,le_trans ?_ (u.collect_le valid i)⟩,?_⟩
  · exact sum_nonneg fun j _ => by split; exact (hz.range j).1; exact le_rfl
  · exact sum_le_sum fun j _ => by split; exact (hz.range j).2; exact le_rfl
  · unfold collect
    rw [sum_comm]
    simpa using hz.mass

include valid in
theorem collected_gain {D : V → ℚ} (h : ∀ i, f i = D (site i)) (z : Fin P.n → ℚ) :
    gain f (u.collect P z) = gain (deficit P D) z := by
  simp only [gain,collect,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (u.name (P.row j).label)]
  · have g := valid.inward j
    rw [ite_eq_left rfl,h,u.location _ g.exterior g.inside.start g.port]
    rfl
  · intro i _ ne
    rw [ite_eq_right (Ne.symm ne),mul_zero]
  · simp

end Labels

/-- All four price bounds needed for a single type of port. -/
structure Marginals (cap f : I → ℚ) (F C : ℚ) : Prop where
  full : ∀ z, Selection cap 1 z → gain f z ≤ F
  part : ∀ γ, γ ≤ 1/2 → ∀ z, Selection cap γ z →
    gain f z ≤ F ∧ gain f z ≤ C ∧ gain f z ≤ C + (1-2*γ)*(C-F)

omit [DecidableEq I] in
theorem marginals {up lo z u : I → ℚ} {r b g E : ℚ}
    (h : Half up f z r) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hl : ∀ i, 0 ≤ lo i) (hx : Best (fun i => up i + lo i) f 1 u)
    (law : gain f lo = b*g) (hg : 0 ≤ g) (hd : b ≤ E) :
    Marginals (fun i => up i + lo i) f (gain f u) ((2 * gain f z)/2 + E*(g*(1-r))) :=
  ⟨hx.optimal,(h.lemma_seven hf hl hx law hg hd).2⟩

/-- Build the pivot side with a farthest table path and the three
interval bounds, using a local length function on the true vertices. -/
theorem side (hs : Shores x T A) (strong : Prices.Strong x T) (hd : Lengths x T Y d)
    (valid : Valid x T v.val A P) (u : Labels x T site cap)
    (bound : ∀ i : T, d i v ≤ 1 - a) (far : ∃ i : T, d i v = 1 - a)
    (mh : Marginals cap (fun j => 1 - a - d (site j) v) F C) :
    ∃ r : Side x T v.val Y P a F, Portions P r.D F C := by
  let D (i : V) := if hi : i ∈ T then 1 - a - d ⟨i,hi⟩ v else 0
  have eq (i : T) : D i = 1 - a - d i v := by simp [D]
  have low (s l) (hl : Legal x T v.val A s l) : 1 - a - D s ≤ fare Y s l := by
    let i : T := ⟨s,hl.route.start⟩
    change 1 - a - D i ≤ _
    rw [eq]
    linarith only [hd.lower i v l hl.route]
  have nn (i) (hi : i ∈ T) : 0 ≤ D i := by
    rw [show D i = 1-a-d ⟨i,hi⟩ v from eq ⟨i,hi⟩]
    exact sub_nonneg.mpr (bound _)
  have link (j : I) : (1 - a - d (site j) v) = D (site j) := (eq _).symm
  have mean := mh.full _ (u.selection valid valid.self_selection)
  rw [u.collected_gain valid link] at mean
  obtain ⟨i,he⟩ := far
  obtain ⟨l,hl⟩ := table hs strong i.property v.property
  have zero : D i = 0 := by rw [eq,he,sub_self]
  refine ⟨⟨valid,D,nn,low,mean,i,l,hl,zero⟩,⟨fun γ hγ z hz => ?_⟩⟩
  have cmp := mh.part γ hγ _ (u.selection valid hz)
  rw [u.collected_gain valid link] at cmp
  exact cmp

end ATSP.Local
