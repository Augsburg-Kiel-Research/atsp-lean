/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.LP.Optima
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Every positive interior price admits an avoiding path (Lemma 13)

A reward-maximizing dual suffices. If a positive shore separates s from t,
take the vertices reachable from s without touching the shore. Its entering
indicator dominates the decrease of the reachability potential on every
support arc. Removing the price and shifting the potential preserves dual
feasibility and the objective, and strictly improves the reward.
-/

@[expose] public section
namespace ATSP.Path
open Matrix Finset Prices

variable {V : Type*} [Fintype V] [DecidableEq V] {s t : V} {x c : Amount V}

abbrev Avoids (x : Amount V) (S : Finset V) : V → V → Prop :=
  Relation.ReflTransGen (fun i j => i ∉ S ∧ j ∉ S ∧ 0 < x (i,j))

theorem avoids {z : Col {s,t} → ℚ} (hz : Stable (terminals s t) c x z)
    {S : Shore {s,t}} (hs : 0 < z (.inl S)) : Avoids x S.val s t := by
  classical
  by_contra ht
  let R (i : V) := Avoids x S.val s i
  have hr : R s := .refl
  have hnr : ¬R t := ht
  have hns : s ∉ S.val := fun h => disjoint_left.mp S.property.2 h (by simp)
  have out {u : V} (hu : R u) : u ∉ S.val := by
    rcases (Relation.ReflTransGen.cases_tail hu) with h|⟨v,_,he⟩
    · exact h.symm ▸ hns
    · exact he.2.1
  let p (i : V) : ℚ := if R i then 1 else 0
  have cost (e : V × V) (he : 0 < x e) : p e.1 - p e.2 ≤ enters S.val e := by
    by_cases h : R e.1
    · by_cases h' : R e.2
      · simp only [p,h,h',ite_true,sub_self,enters]
        split <;> simp
      · have hv : e.2 ∈ S.val := by
          by_contra hv
          exact h' (Relation.ReflTransGen.tail h ⟨out h,hv,he⟩)
        simp [p,h,h',enters,hv,out h]
    · have hp : 0 ≤ p e.2 := by unfold p; split <;> simp
      have ha : 0 ≤ enters S.val e := by unfold enters; split <;> simp
      have he' : p e.1 = 0 := ite_eq_right h
      linarith
  let d := z (.inl S)
  let shift : Col {s,t} → ℚ := Sum.elim (fun _ => 0) p
  let y := z - Pi.single (.inl S) d + d • shift
  have eff (f : Col {s,t} → ℚ) :
      f ⬝ᵥ y = f ⬝ᵥ z - f (.inl S) * d + d * (f ⬝ᵥ shift) := by
    unfold y
    rw [dotProduct_add,dotProduct_sub,dotProduct_single,dotProduct_smul,smul_eq_mul]
  have ok : Supports (terminals s t) c x y := by
    refine ⟨fun T => ?_,fun e he => ?_,?_⟩
    · by_cases h : T = S
      · simp [y,shift,h,d]
      · simpa [y,shift,Pi.single_apply,h] using hz.1.nonneg T
    · rw [← eval_arc]
      change constraints {s,t} (.inl e) ⬝ᵥ y ≤ _
      have hh : constraints {s,t} (.inl e) ⬝ᵥ shift = p e.1 - p e.2 := by
        change (constraints {s,t} *ᵥ shift) (.inl e) = _
        rw [eval_arc]
        simp [shift,Prices.charge]
      have h0 : constraints {s,t} (.inl e) ⬝ᵥ z ≤ c e :=
        (eval_arc z e).trans_le (hz.1.bound _ he)
      rw [eff,hh,show constraints {s,t} (.inl e) (.inl S) = enters S.val e from rfl]
      have hp := mul_le_mul_of_nonneg_right (cost e he) hs.le
      change (p e.1 - p e.2) * d ≤ enters S.val e * d at hp
      linarith
    · have hh : objective {s,t} (terminals s t) ⬝ᵥ shift = 1 := by
        rw [eval_value]
        simp [value,shift,terminals,sub_mul,sum_sub_distrib]
        simp [p,hr,hnr]
      rw [eff,hh,show objective {s,t} (terminals s t) (.inl S) = 1 from rfl,
        one_mul,mul_one,sub_add_cancel]
      exact hz.1.covers
  have h := hz.2 y ok
  have he : reward {s,t} ⬝ᵥ shift = 0 := by
    simp [reward,shift,dotProduct,Fintype.sum_sum_type]
  rw [eff,he,mul_zero,add_zero,show reward {s,t} (.inl S) = -weight S.val from rfl] at h
  have hp : 0 < weight S.val := by
    have hh := weight_mono (show (∅ : Finset V) ⊂ S.val from empty_ssubset.mpr S.property.1)
    simpa [show weight (∅ : Finset V) = 0 by simp [weight]] using hh
  have hd : 0 < d := hs
  rw [neg_mul,sub_neg_eq_add,add_le_iff_nonpos_right] at h
  exact (mul_pos hp hd).not_ge h

/-- A path optimum with a laminar strong system whose positive shores
are all avoidable. The potential convention is π(t) − π(s) = p. -/
theorem avoiding_system (c : DirectedMetric V) (hst : s ≠ t) :
    ∃ x, PathFeasible s t x ∧ (∀ u, PathFeasible s t u → price c.cost x ≤ price c.cost u) ∧
      ∃ (Y : Shore {s,t} → ℚ) (π : V → ℚ),
        System (terminals s t) (arcCost c) x Y π ∧
        (∑ S, Y S) + (π s - π t) = price c.cost x ∧
        ∀ S, 0 < Y S → Avoids x S.val s t := by
  obtain ⟨u,hu,_⟩ := Prices.path c hst
  have hc : 0 ≤ penalized c := by
    intro e
    unfold penalized
    split
    · exact zero_le_one
    · exact c.nonneg _ _
  obtain ⟨x,hx,hz⟩ := exists_optimal hc ⟨u,((path_iff hst).mp hu).1⟩
  obtain ⟨z,hstable⟩ := exists_stable hz
  obtain ⟨val,tight,eq⟩ := hstable.1.exact hx.toFeasible
  have diag (i) : x (i,i) = 0 := by
    by_contra hn
    have hh := eq (i,i) ((show 0 ≤ x (i,i) from hx.nonneg _).lt_of_ne (Ne.symm hn))
    simp [Prices.charge,enters,penalized] at hh
  rw [eval_value,penalized_price c diag] at val
  refine ⟨x,(path_iff hst).mpr ⟨hx.toFeasible,diag⟩,fun w hw => ?_,
    z ∘ Sum.inl,z ∘ Sum.inr,⟨hstable.1.nonneg,tight,fun _ _ => hstable.laminar,
      fun _ => hstable.strong,?_,?_⟩,?_,fun _ hs => avoids hstable hs⟩
  · rw [← penalized_price c diag,← penalized_price c hw.diag]
    exact hx.minimal _ ((path_iff hst).mp hw).1
  · rintro ⟨i,j⟩ he
    have hne : i ≠ j := by rintro rfl; rw [diag] at he; exact lt_irrefl _ he
    simpa [penalized,arcCost,hne] using eq (i,j) he
  · rw [arc_price]
    exact val
  · simpa [value,terminals,sub_mul,sum_sub_distrib] using val

end ATSP.Path
