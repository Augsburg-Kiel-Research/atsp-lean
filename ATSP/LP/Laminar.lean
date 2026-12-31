/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.LP.Prices
public import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Laminar prices on strongly connected shores

A single strictly increasing and strictly concave function of cardinality
suffices for both tie breaks. Only the support equations have to be preserved.
The source-side argument is valid also when the terminals are distinct. -/

@[expose] public section
namespace ATSP.Prices
open Matrix Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {B : Finset V}
variable {b : V → ℚ} {c x : Amount V} {z : Col B → ℚ}

def weight (S : Finset V) : ℚ :=
  (2 * Fintype.card V + 1 - (S.card : ℚ)) * S.card

omit [DecidableEq V] in
theorem weight_mono {S T : Finset V} (h : S ⊂ T) : weight S < weight T := by
  have a : (S.card : ℚ) < T.card := by exact_mod_cast card_lt_card h
  have b : (T.card : ℚ) ≤ Fintype.card V := by exact_mod_cast card_le_univ T
  have hp := mul_pos (sub_pos.mpr a)
    (show (0 : ℚ) < 2 * Fintype.card V + 1 - T.card - S.card by linarith)
  unfold weight
  linarith

omit [DecidableEq V] in
theorem weight_nonneg (S : Finset V) : 0 ≤ weight S := by
  have h : (S.card : ℚ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
  have hp : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
  exact mul_nonneg (by linarith) hp

theorem weight_cross {S T : Finset V} (h₁ : ¬ S ⊆ T) (h₂ : ¬ T ⊆ S) :
    weight (S ∩ T) + weight (S ∪ T) < weight S + weight T := by
  have a : ((S ∩ T).card : ℚ) < S.card := by
    exact_mod_cast card_lt_card (show S ∩ T ⊂ S from
      ⟨inter_subset_left, fun h => h₁ (Subset.trans h inter_subset_right)⟩)
  have d : ((S ∩ T).card : ℚ) < T.card := by
    exact_mod_cast card_lt_card (show S ∩ T ⊂ T from
      ⟨inter_subset_right, fun h => h₂ (Subset.trans h inter_subset_left)⟩)
  have hm : ((S ∪ T).card : ℚ) = S.card + (T.card : ℚ) - (S ∩ T).card := by
    apply eq_sub_of_add_eq
    exact_mod_cast card_union_add_card_inter S T
  unfold weight
  rw [hm]
  linarith only [mul_pos (sub_pos.mpr a) (sub_pos.mpr d)]

def reward (B : Finset V) : Col B → ℚ := Sum.elim (fun S => -weight S.val) 0

def Stable (b : V → ℚ) (c x : Amount V) (z : Col B → ℚ) : Prop :=
  Supports b c x z ∧ ∀ z' : Col B → ℚ, Supports b c x z' → reward B ⬝ᵥ z' ≤ reward B ⬝ᵥ z

theorem exists_stable (h : ∃ z : Col B → ℚ, Supports b c x z) :
    ∃ z : Col B → ℚ, Stable b c x z := by
  let I := {e : V × V // 0 < x e} ⊕ Shore B ⊕ Unit
  let A : Matrix I (Col B) ℚ := Matrix.of <| Sum.elim
    (fun e => constraints B (.inl e.val))
    (Sum.elim (fun S => constraints B (.inr S)) (fun _ => -objective B b))
  let r : I → ℚ := Sum.elim (fun e => c e.val) (Sum.elim 0 (fun _ => -(c ⬝ᵥ x)))
  have eq (z : Col B → ℚ) : A *ᵥ z ≤ r ↔ Supports b c x z := by
    constructor
    · intro hz
      refine ⟨fun S => ?_, fun e he => ?_, ?_⟩
      · have hh : (constraints B *ᵥ z) (.inr S) ≤ 0 := hz (.inr (.inl S))
        rwa [eval_shore, neg_nonpos] at hh
      · rw [← eval_arc]
        exact hz (.inl ⟨e,he⟩)
      · have hh : (-objective B b) ⬝ᵥ z ≤ -(c ⬝ᵥ x) := hz (.inr (.inr ()))
        rwa [neg_dotProduct, neg_le_neg_iff] at hh
    · rintro hz (⟨e,he⟩ | S | _)
      · exact (eval_arc z e).trans_le (hz.bound e he)
      · exact (eval_shore z S).trans_le (neg_nonpos.mpr (hz.nonneg S))
      · exact (neg_dotProduct _ _).trans_le (neg_le_neg hz.covers)
  obtain ⟨u,hu⟩ := h
  have upper : BddAbove ((reward B ⬝ᵥ ·) '' {z | A *ᵥ z ≤ r}) := by
    refine ⟨0, Set.forall_mem_image.mpr fun z hz => ?_⟩
    rw [dotProduct]
    apply sum_nonpos
    rintro (S | v) _
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (weight_nonneg _))
        (((eq z).mp hz).nonneg S)
    · exact (zero_mul _).le
  obtain ⟨z,hz,hm⟩ := Matrix.exists_isGreatest_of_bddAbove A r (reward B)
    ⟨u,(eq u).mpr hu⟩ upper
  exact ⟨z,(eq z).mp hz, fun w hw => hm.2 ⟨w, (eq w).mpr hw, rfl⟩⟩


/-- Simultaneous two-shore exchange. The old shores may be equal, as may the
new ones. Charging half the smaller price avoids all distinctness conditions. -/
theorem Stable.exchange (hz : Stable b c x z) {S T : Shore B}
    (hs : 0 < z (.inl S)) (ht : 0 < z (.inl T)) (I U : Shore B)
    (dom : ∀ e, 0 < x e →
      enters I.val e + enters U.val e ≤ enters S.val e + enters T.val e) :
    weight S.val + weight T.val ≤ weight I.val + weight U.val := by
  let d := min (z (.inl S)) (z (.inl T)) / 2
  have hd : 0 < d := half_pos (lt_min hs ht)
  let a (R : Shore B) : Col B → ℚ := Pi.single (.inl R) d
  let w := z + a I + a U - a S - a T
  have eff (f : Col B → ℚ) :
      f ⬝ᵥ w = f ⬝ᵥ z + (f (.inl I) + f (.inl U) - (f (.inl S) + f (.inl T))) * d := by
    simp only [w, a, dotProduct_sub, dotProduct_add, dotProduct_single]
    ring
  have good : Supports b c x w := by
    refine ⟨fun R => ?_, fun e he => ?_, ?_⟩
    · have hp (A : Shore B) : 0 ≤ a A (.inl R) := by
        simp only [a, Pi.single_apply]
        split <;> first | exact hd.le | exact le_rfl
      have small (A : Shore B) (ha : min (z (.inl S)) (z (.inl T)) ≤ z (.inl A)) :
          a A (.inl R) ≤ z (.inl R) / 2 := by
        by_cases h : R = A
        · subst R; simpa [a, d] using div_le_div_of_nonneg_right ha (by decide : (0:ℚ) ≤ 2)
        · simpa [a, Pi.single_apply, h] using div_nonneg (hz.1.nonneg R) (by decide : (0 : ℚ) ≤ 2)
      simp only [w, Pi.sub_apply, Pi.add_apply]
      linarith only [hp I, hp U, small S (min_le_left _ _), small T (min_le_right _ _)]
    · rw [← eval_arc]
      change constraints B (.inl e) ⬝ᵥ w ≤ _
      rw [eff]
      refine (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (dom e he)) hd.le)).trans ?_
      exact (eval_arc z e).trans_le (hz.1.bound e he)
    · rw [eff]
      simpa [objective] using hz.1.covers
  have pref := hz.2 w good
  rw [eff, add_le_iff_nonpos_right] at pref
  have h := nonpos_of_mul_nonpos_left pref hd
  simp only [reward, Sum.elim_inl] at h
  linarith

omit [Fintype V] in
theorem enters_submodular (S T : Finset V) (e : V × V) :
    enters (S ∩ T) e + enters (S ∪ T) e ≤ enters S e + enters T e := by
  by_cases a : e.1 ∈ S <;> by_cases b : e.2 ∈ S <;>
    by_cases c : e.1 ∈ T <;> by_cases d : e.2 ∈ T <;>
      simp [enters, a, b, c, d]

theorem Stable.laminar (hz : Stable b c x z) {S T : Shore B}
    (hs : 0 < z (.inl S)) (ht : 0 < z (.inl T)) :
    Disjoint S.val T.val ∨ S.val ⊆ T.val ∨ T.val ⊆ S.val := by
  by_contra! h
  let I : Shore B := ⟨S.val ∩ T.val, not_disjoint_iff_nonempty_inter.mp h.1,
    Disjoint.mono_left inter_subset_left S.property.2⟩
  let U : Shore B := ⟨S.val ∪ T.val, S.property.1.mono subset_union_left,
    disjoint_union_left.mpr ⟨S.property.2, T.property.2⟩⟩
  exact (weight_cross h.2.1 h.2.2).not_ge
    (hz.exchange hs ht I U (fun e _ => enters_submodular S.val T.val e))


def Strong (x : Amount V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S,
    Relation.ReflTransGen (fun i j => i ∈ S ∧ j ∈ S ∧ 0 < x (i,j)) u v

/-- If u cannot reach v, the vertices reaching v form a proper nonempty
shore whose entering indicator can only decrease on support arcs. -/
theorem Stable.strong (hz : Stable b c x z) {S : Shore B} (hs : 0 < z (.inl S)) :
    Strong x S.val := by
  classical
  intro u hu v hv
  by_contra hn
  let R (i j : V) := i ∈ S.val ∧ j ∈ S.val ∧ 0 < x (i,j)
  let D := S.val.filter fun w => Relation.ReflTransGen R w v
  have sub : D ⊆ S.val := filter_subset _ _
  have lt : D ⊂ S.val := ⟨sub, fun h => hn (mem_filter.mp (h hu)).2⟩
  let T : Shore B := ⟨D, ⟨v, mem_filter.mpr ⟨hv, .refl⟩⟩, Disjoint.mono_left sub S.property.2⟩
  have less (e : V × V) (he : 0 < x e) : enters D e ≤ enters S.val e := by
    unfold enters
    split
    · rename_i h
      obtain ⟨hj, hr⟩ := mem_filter.mp h.1
      have hi : e.1 ∉ S.val := fun hi =>
        h.2 (mem_filter.mpr ⟨hi, Relation.ReflTransGen.head (show R e.1 e.2 from ⟨hi,hj,he⟩) hr⟩)
      simp [hj,hi]
    · split <;> simp
  have bad : weight S.val + weight S.val ≤ weight D + weight D :=
    hz.exchange hs hs T T fun e he => add_le_add (less e he) (less e he)
  linarith only [bad, weight_mono lt]

/-- Support equations with an exact objective. All positively priced shores
are tight, laminar and strongly connected. -/
structure System (b : V → ℚ) (c x : Amount V) (Y : Shore B → ℚ) (π : V → ℚ) : Prop where
  nonneg : ∀ S, 0 ≤ Y S
  tight : ∀ S, 0 < Y S → incoming x S.val = 1
  laminar : ∀ S T, 0 < Y S → 0 < Y T → Disjoint S.val T.val ∨ S.val ⊆ T.val ∨ T.val ⊆ S.val
  strong : ∀ S, 0 < Y S → Strong x S.val
  cost : ∀ e, 0 < x e → charge Y π e = c e
  total : value b Y π = c ⬝ᵥ x

theorem exists_system (hc : 0 ≤ c) (h : ∃ u, Feasible B b u) :
    ∃ x, Optimal B b c x ∧ ∃ (Y : Shore B → ℚ) (π : V → ℚ), System b c x Y π := by
  obtain ⟨x, hx, h₁⟩ := exists_optimal hc h
  obtain ⟨z, hz⟩ := exists_stable h₁
  obtain ⟨val, tight, eq⟩ := hz.1.exact hx.toFeasible
  rw [eval_value] at val
  exact ⟨x, hx, z ∘ Sum.inl, z ∘ Sum.inr, hz.1.nonneg, tight, fun _ _ => hz.laminar,
    fun _ => hz.strong, eq, val⟩

end ATSP.Prices
