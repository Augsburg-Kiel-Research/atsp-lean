/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Flow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Complementary path capacities in Lemma 6

The original unit flow leaves the pivot. Its reversal and the forward
remainder each supply a unit to the pivot. Both have zero divergence
on sets missing the pivot, and neither can exit a tight central set.
-/

@[expose] public section
namespace ATSP.Local
open Finset Path Network Prices Rank

variable {V : Type*} [DecidableEq V] [Fintype V] {T R : Finset V} {v i j : V}
    {x f g : Amount V} {s : V} {l : List V}

structure Supply (x f : Amount V) (T : Finset V) (v : V) : Prop extends Demand f T v 1 where
  le : ∀ a, f a ≤ x a

theorem supply_pair (hx : TourFeasible x) (ht : T ≠ univ) (hv : v ∈ T) :
    ∃ f g, Supply x f T v ∧ Supply (rev x) g T v ∧
      ∀ R ⊆ T, v ∉ R → incoming f R + incoming g R = incoming x R := by
  obtain ⟨r,hr⟩ := sdiff_nonempty.mpr (show ¬univ ⊆ T from
    fun h => ht (Subset.antisymm (subset_univ T) h))
  have hr' := (mem_sdiff.mp hr).2
  obtain ⟨y,hy,hyv⟩ := ((tourFeasible_iff_rootFlows v x).mp hx).2.2.2 r
    (fun h => hr' (h ▸ hv))
  have hy0 (a : V × V) : 0 ≤ y a := hy.1 _ _
  have hyle (a : V × V) : y a ≤ x a := hy.2.1 _ _
  have net (i) (hi : i ∈ T) : div y i = if i = v then 1 else 0 := by
    by_cases iv : i = v
    · simpa [iv] using hyv
    rw [ite_eq_right iv]
    exact hy.realNetOut_eq_zero iv (fun he => hr' (he ▸ hi))
  have fn (i) : div (x-y) i = -div y i := by
    have hh := hx.balance i
    simp only [div,Pi.sub_apply,sum_sub_distrib] at hh ⊢
    linarith
  have hf : Supply x (x-y) T v := by
    refine ⟨⟨fun a => sub_nonneg.mpr (hyle a),fun i hi => ?_⟩,fun a => sub_le_self _ (hy0 a)⟩
    rw [fn,net i hi]
    split <;> simp
  have hg : Supply (rev x) (rev y) T v := by
    refine ⟨⟨fun a => hy0 _,fun i hi => ?_⟩,fun a => hyle _⟩
    rw [show div (rev y) i = -div y i by simp [div,rev],net i hi]
    split <;> simp
  refine ⟨x-y,rev y,hf,hg,fun R sub hn => ?_⟩
  have hc : incoming (rev y) R = incoming y R := by
    change outgoing y R = incoming y R
    apply sub_eq_zero.mp
    rw [← sum_div]
    exact sum_eq_zero fun i hi => (net i (sub hi)).trans
      (ite_eq_right (fun (he : i = v) => hn (he ▸ hi)))
  rw [hc]
  simp only [incoming,Pi.sub_apply,sum_sub_distrib,sub_add_cancel]

theorem Supply.incoming_le (h : Supply x f T v) (R : Finset V) :
    incoming f R ≤ incoming x R :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => h.le _

theorem Supply.closed (h : Supply x f T v) (hr : R ⊆ T) (hv : v ∈ R)
    (ht : incoming x R = 1) (hi : i ∈ R) (he : 0 < f (i,j)) : j ∈ R := by
  have eq := h.cut hr
  rw [ite_eq_left hv] at eq
  have upper := (h.incoming_le R).trans_eq ht
  by_contra hn
  have out : f (i,j) ≤ outgoing f R :=
    (single_le_sum (f := fun u => f (i,u)) (fun _ _ => h.nn _)
      (mem_sdiff.mpr ⟨mem_univ _,hn⟩)).trans
      (single_le_sum (f := fun u => ∑ w ∈ univ \ R, f (u,w))
        (fun _ _ => sum_nonneg fun _ _ => h.nn _) hi)
  linarith

omit [Fintype V] in
theorem once_of_closed (h : Route f T s v l)
    (hc : ∀ i j, i ∈ R → 0 < f (i,j) → j ∈ R) : Once R s l := by
  induction l generalizing s with
  | nil => unfold Once entries; rw [Network.charge]; split <;> simp
  | cons i l ih =>
    have ht := ih h.tail
    unfold Once at ht ⊢
    rw [entries_cons]
    by_cases hs : s ∈ R
    · have hi := hc _ _ hs h.walk.1.rel
      simpa [enters,hs,hi] using ht
    · by_cases hi : i ∈ R <;> simp [enters,hs,hi] at ht ⊢ <;> linarith

theorem Piece.incoming (p : Piece V) (R : Finset V) :
    ATSP.incoming p.arcs R = enters R p.label + entries R p.start p.tail := by
  have eq := visits_cost (fun i j => enters R (i,j)) p.outside (p.start :: p.tail)
  rw [price,← Fintype.sum_prod_type' (f := fun i j =>
    enters R (i,j) * visits p.outside (p.start :: p.tail) (i,j))] at eq
  rw [← incoming_eq,← show (∑ e, enters R e * p.arcs e) =
      enters R p.label + entries R p.start p.tail from eq]
  exact sum_congr rfl fun _ _ => mul_comm _ _

end ATSP.Local
