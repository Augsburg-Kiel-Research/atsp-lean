/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Barrier
import Mathlib.Data.Finset.Max

/-! # A source component in the marked part of a low block -/

@[expose] public section
namespace ATSP.Deletion
open Finset Network Network.Portions Network.Stages
variable {V : Type*} [DecidableEq V] [Fintype V] {B S W M : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n}


variable {Q U : Finset V} {u v w : V} {l : List V}

structure Source (x : Amount V) (Q U : Finset V) : Prop where
  subset : U ⊆ Q
  ne : U.Nonempty
  strong : Prices.Strong x U
  closed : ∀ {a b}, a ∈ Q → b ∈ U → reach x Q a b → a ∈ U

omit [DecidableEq V] [Fintype V] in
theorem source (x : Amount V) (h : Q.Nonempty) : ∃ U, Source x Q U := by
  classical
  obtain ⟨v,hv,hm⟩ := exists_min_image Q (fun u => (past x Q u).card) h
  have eq (u) (hu : u ∈ past x Q v) : past x Q u = past x Q v :=
    eq_of_subset_of_card_le (past_sub (mem_filter.mp hu).2) (hm _ (mem_filter.mp hu).1)
  have hc : ∀ {a b}, a ∈ Q → b ∈ past x Q v → reach x Q a b → a ∈ past x Q v :=
    fun {a b} ha hb hr => mem_filter.mpr ⟨ha,hr.trans (mem_filter.mp hb).2⟩
  refine ⟨past x Q v,⟨filter_subset _ _,⟨v,mem_filter.mpr ⟨hv,.refl⟩⟩,?_,hc⟩⟩
  intro i hi j hj
  have h : reach x Q i j := (mem_filter.mp (show i ∈ past x Q j by rwa [eq j hj])).2
  induction h with
  | refl => exact .refl
  | @tail k j _ he ih =>
    have hk := hc he.1 hj (.single he)
    exact (ih hk).tail ⟨hk,hj,he.2.2⟩

omit [DecidableEq V] [Fintype V] in
theorem Source.start (h : Source x Q U) (r : Path.Route x Q u v l)
    (hw : w ∈ u :: l) (hu : w ∈ U) : u ∈ U := by
  induction l generalizing u with
  | nil => simp only [List.mem_singleton] at hw; exact hw ▸ hu
  | cons a l ih =>
    rcases List.mem_cons.mp hw with rfl|hw
    · exact hu
    exact h.closed r.start (ih r.tail hw) (.single ⟨r.start,r.tail.start,r.walk.1.rel⟩)

omit [DecidableEq V] [Fintype V] in
theorem Source.entire (h : Source x Q U) (r : Path.Route x Q u v l)
    (hv : v ∈ U) : ∀ w ∈ u :: l, w ∈ U := by
  induction l generalizing u with
  | nil =>
    intro w hw
    simp only [List.mem_singleton] at hw
    subst w
    exact h.start r (List.mem_of_getLast? r.last) hv
  | cons a l ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact h.start r (List.mem_of_getLast? r.last) hv
    exact ih r.tail w hw

theorem Source.live_until (h : Source x ((f i).zone ∩ M) U)
    (hi : Exposed F W M i) (m : Marked F W M)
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
  exact h.closed (sub' hu) hv (grow (sys.strong R hp) hu hv' sub')

theorem Source.stage (h : Source x ((f i).zone ∩ M) U)
    (hi : Exposed F W M i) (m : Marked F W M)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (lt : i < j) (hd : Disjoint U (f j).prior) (hv : v ∈ U) (hz : v ∈ (f j).zone) :
    F.Above i j ∧ U ⊆ (f j).zone := by
  have hj := h.live_until hi m sys hd
  have hs := (f i).progress.1.trans (F.schedule.order lt)
  have hu := (mem_inter.mp (h.subset hv)).1
  have sub := (f i).block.later (f j).block.toCell hs (not_disjoint_iff.mpr ⟨v,hu,hz⟩)
  have le := (F.owner j).2.2 _ (retained_mono Y hs (F.owner i).1) (sub.trans (F.owner i).2.1)
  have he : F.W j = W := by
    refine Subset.antisymm (hi.1.1 ▸ le) ?_
    by_contra hn
    exact (mem_live.mp (hj hv)).2.2 _ (F.owner j).1 ⟨hi.1.1 ▸ le,hn⟩ ((F.owner j).2.1 hz)
  exact ⟨⟨lt,hi.1.1.trans he.symm,sub⟩,(F.owner j).component (f j).block sys
    (he.symm ▸ hj) h.strong (not_disjoint_iff.mpr ⟨v,hz,hv⟩)⟩

end ATSP.Deletion
