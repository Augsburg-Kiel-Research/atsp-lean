/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Blocks
public import ATSP.Network.RankQuotient
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-! # Constructing the ranks

Only the innermost retained shore of an image is needed. Break ties between
shores of equal size by a fixed numbering. The supporting set in Lemma 1
is then the innermost shore itself. The argument works before or after
contraction. -/

@[expose] public section
noncomputable section
namespace ATSP.Deletion
open Finset Prices

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}

def code (S : Finset V) : ℕ :=
  (Fintype.card V - S.card) * Fintype.card (Finset V) + (Fintype.equivFin (Finset V) S).val

omit [DecidableEq V] in
theorem code_lt (h : S.card < T.card) : code T < code S := by
  have hc := card_le_univ T
  have hl : Fintype.card V - T.card + 1 ≤ Fintype.card V - S.card := by omega
  have hm := Nat.mul_le_mul_right (Fintype.card (Finset V)) hl
  rw [Nat.add_mul,one_mul] at hm
  have := (Fintype.equivFin (Finset V) T).isLt
  unfold code
  omega

omit [DecidableEq V] in
theorem code_inj (h : code T = code S) : T = S := by
  rcases lt_trichotomy S.card T.card with ht|ht|ht
  · exact False.elim ((code_lt ht).ne h)
  · unfold code at h
    rw [ht] at h
    exact (Fintype.equivFin (Finset V)).injective
      (Fin.ext (Nat.add_left_cancel h))
  · exact False.elim ((code_lt ht).ne h.symm)

def Container (F : Finset (Finset V)) (i : V) (L : Finset V) : Prop :=
  L ∈ F ∧ i ∈ L ∧ ∀ T ∈ F, i ∈ T → L ⊆ T

structure Ranked (F : Finset (Finset V)) (x : Amount V) (N : Finset V)
    (r : V → ℕ) : Prop where
  supports : Rank.Supports r N x
  same : ∀ i j, r i = r j ↔ ∀ T ∈ F, (i ∈ T ↔ j ∈ T)
  higher : ∀ i j, (∀ T ∈ F, i ∈ T → j ∈ T) → r i ≤ r j

theorem ranking {F : Finset (Finset V)} {N : Finset V} (root : univ ∈ F)
    (lam : ∀ A ∈ F, ∀ D ∈ F, Disjoint A D ∨ A ⊆ D ∨ D ⊆ A)
    (tight : ∀ A ∈ F, A ≠ univ → incoming x A = 1 ∧ ∃ i ∈ A, i ∉ N) :
    ∃ r, Ranked F x N r := by
  have exists_inner (i : V) : ∃ L, Container F i L := by
    obtain ⟨L,hl,hm⟩ := exists_min_image (F.filter (fun L => i ∈ L)) Finset.card
      ⟨univ,mem_filter.mpr ⟨root,mem_univ _⟩⟩
    obtain ⟨hF,hi⟩ := mem_filter.mp hl
    refine ⟨L,hF,hi,fun A ha hia => ?_⟩
    rcases lam L hF A ha with hd|hd|hd
    · exact False.elim (disjoint_left.mp hd hi hia)
    · exact hd
    · exact (eq_of_subset_of_card_le hd (hm A (mem_filter.mpr ⟨ha,hia⟩))).symm.subset
  choose L hl using exists_inner
  let r (i : V) := code (L i)
  have le (i j : V) (h : j ∈ L i) : r i ≤ r j := by
    have sub := (hl j).2.2 _ (hl i).1 h
    by_cases eq : L i = L j
    · simp [r,eq]
    exact (code_lt (card_lt_card ⟨sub,fun h => eq (Subset.antisymm h sub)⟩)).le
  have mono (i j : V) (h : ∀ A ∈ F, i ∈ A → j ∈ A) : r i ≤ r j :=
    le i j (h _ (hl i).1 (hl i).2.1)
  have mem (i j : V) (h : r j = r i) : j ∈ L i := (code_inj h) ▸ (hl j).2.1
  refine ⟨r,?_,?_,mono⟩
  · intro i _
    exact ⟨L i,mem i,le i,or_iff_not_imp_left.mpr (tight _ (hl i).1)⟩
  · intro i j
    constructor
    · intro he A ha
      exact ⟨fun h => (hl i).2.2 _ ha h (mem _ _ he.symm),
        fun h => (hl j).2.2 _ ha h (mem _ _ he)⟩
    · intro h
      exact le_antisymm (mono i j fun A ha => (h _ ha).mp) (mono j i fun A ha => (h _ ha).mpr)

def retained (Y : Shore B → ℚ) (S : Finset V) : Finset (Finset V) :=
  insert univ ((univ.filter fun R => 0 < Y R ∧ ¬Disjoint R.val S).image Subtype.val)

theorem mem_retained {U : Finset V} :
    U ∈ retained Y S ↔ U = univ ∨ ∃ R, 0 < Y R ∧ ¬Disjoint R.val S ∧ R.val = U := by
  simp [retained,and_assoc]

theorem rank_exists (h : System 0 (arcCost c) x Y π) (S : Finset V) :
    ∃ r, Ranked (retained Y S) x (univ \ S) r := by
  apply ranking (mem_retained.mpr (.inl rfl))
  · intro A ha D hd
    rcases mem_retained.mp ha with rfl | ⟨R,hp,_,rfl⟩
    · exact .inr (.inr (subset_univ _))
    rcases mem_retained.mp hd with rfl | ⟨Q,hq,_,rfl⟩
    · exact .inr (.inl (subset_univ _))
    exact h.laminar _ _ hp hq
  · intro A ha hn
    obtain ⟨R,hp,hm,rfl⟩ := (mem_retained.mp ha).resolve_left hn
    obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hm
    exact ⟨h.tight R hp,i,hi,fun hu => (mem_sdiff.mp hu).2 hi'⟩

theorem Cell.local_rank (ht : Cell x Y S T) {r : V → ℕ}
    (hr : Ranked (retained Y S) x (univ \ S) r) {i j : V} (hi : i ∈ T) (hj : j ∈ T) :
    r i = r j := by
  apply (hr.same i j).mpr
  intro U hu
  rcases mem_retained.mp hu with rfl | ⟨R,hp,hm,rfl⟩
  · simp
  exact ⟨ht.uniform R hp hm i hi j hj,ht.uniform R hp hm j hj i hi⟩

end ATSP.Deletion
