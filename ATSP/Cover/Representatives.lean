/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Euler
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Joining directed cycle covers (Appendix E)

Keep every vertex ranked below both of its neighbors in the permutation.
Each cycle has at least one such vertex, and the set of retained vertices is
disjoint from its image. This gives the same halving bound as choosing a
single representative per cycle without having to enumerate the cycles.
-/

@[expose] public section
namespace ATSP.Cover

open Finset Network
variable {V : Type*} {U : Finset V}

/-- Total price of a permutation of the set of active vertices. -/
def cost (c : DirectedMetric V) (σ : Equiv.Perm U) : ℚ :=
  ∑ i : U, c.cost i (σ i)

/-- The conclusion of Lemma 9 with a common upper bound for all subsets. -/
def CoverBound (c : DirectedMetric V) (P : ℚ) : Prop :=
  ∀ U : Finset V, 2 ≤ U.card → ∃ σ : Equiv.Perm U, (∀ i, σ i ≠ i) ∧ cost c σ ≤ P

/-- All strict local minima, tested at the heads and tails of directed arcs. -/
def minima (rank : V → ℕ) (σ : Equiv.Perm U) : Finset U :=
  univ.filter fun i => rank i < rank (σ i) ∧ rank i < rank (σ.symm i)

private theorem minima_mem {rank : V → ℕ} {σ : Equiv.Perm U} (i : U) :
    i ∈ minima rank σ ↔ rank i < rank (σ i) ∧ rank i < rank (σ.symm i) := by
  simp [minima]

variable [DecidableEq V]

def representatives (rank : V → ℕ) (σ : Equiv.Perm U) : Finset V :=
  (minima rank σ).image Subtype.val

theorem representatives_half (rank : V → ℕ) (σ : Equiv.Perm U) :
    (representatives rank σ).card ≤ U.card / 2 := by
  let R := minima rank σ
  have hd : Disjoint R (R.image σ) := by
    refine disjoint_left.mpr ?_
    intro i hi him
    obtain ⟨j, hj, rfl⟩ := mem_image.mp him
    have le := ((minima_mem j).mp hj).1
    have lt := ((minima_mem (σ j)).mp hi).2
    rw [σ.symm_apply_apply] at lt
    exact lt.asymm le
  have sz := card_le_univ (R ∪ R.image σ)
  rw [card_union_of_disjoint hd, card_image_of_injective _ σ.injective, Fintype.card_coe] at sz
  rw [representatives, card_image_of_injective _ Subtype.val_injective]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rw [Nat.mul_two]; exact sz)

private theorem hit {rank : V → ℕ} (hr : Function.Injective rank)
    {σ : Equiv.Perm U} (hd : ∀ i, σ i ≠ i)
    {p : V → Prop} (hp : ∀ i : U, p i ↔ p (σ i))
    (i : U) (hi : p i) : ∃ v ∈ representatives rank σ, p v := by
  classical
  let A := univ.filter (fun j : U => p j)
  obtain ⟨j, hj, hmin⟩ := exists_min_image A (fun j => rank j)
    ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have pj : p j := (mem_filter.mp hj).2
  have step (k : U) (hk : p k) (hne : k ≠ j) : rank j < rank k := by
    apply lt_of_le_of_ne (hmin k (mem_filter.mpr ⟨mem_univ _, hk⟩))
    exact fun he => hne (Subtype.ext (hr he.symm))
  refine ⟨j, mem_image.mpr ⟨j, (minima_mem j).mpr ⟨step _ ((hp j).mp pj) (hd j), ?_⟩, rfl⟩, pj⟩
  apply step
  · apply (hp _).mpr
    rwa [σ.apply_symm_apply]
  · intro he
    exact hd j ((congrArg σ he).symm.trans (σ.apply_symm_apply _))

/-- One directed copy of each permutation arc, extended by zero to the whole graph. -/
def arcs (σ : Equiv.Perm U) : Amount V :=
  fun e => ∑ i : U, if e.1 = (i : V) ∧ e.2 = (σ i : V) then 1 else 0

theorem arcs_integral (σ : Equiv.Perm U) : Multiplicities (arcs σ) := by
  intro e
  simp only [arcs, sum_boole]
  exact ⟨_, rfl⟩

private theorem arcs_pos (σ : Equiv.Perm U) (i : U) : 0 < arcs σ (i,σ i) := by
  rw [arcs]
  apply sum_pos'
  · intro j _
    split <;> simp
  · exact ⟨i, mem_univ _, by simp⟩

/-- The nonzero arcs do not cross this shore in either direction. -/
def Closed (S : Finset V) (x : Amount V) : Prop :=
  ∀ i j, 0 < x (i,j) → (i ∈ S ↔ j ∈ S)

/-- Every active vertex belongs to the same weak component. -/
def Linked (U : Finset V) (x : Amount V) : Prop :=
  ∀ S : Finset V, Closed S x → (∀ v ∈ U, v ∈ S) ∨ ∀ v ∈ U, v ∉ S

theorem linked_add {rank : V → ℕ} (hr : Function.Injective rank)
    {σ : Equiv.Perm U} (hd : ∀ i, σ i ≠ i)
    {x : Amount V} (hx : Multiplicities x) (h : Linked (representatives rank σ) x) :
    Linked U (arcs σ + x) := by
  intro S hs
  have step (i : U) : (i : V) ∈ S ↔ (σ i : V) ∈ S :=
    hs _ _ (add_pos_of_pos_of_nonneg (arcs_pos σ i) (hx.nonneg _))
  have hc : Closed S x := fun i j hp =>
    hs i j (add_pos_of_nonneg_of_pos ((arcs_integral σ).nonneg _) hp)
  rcases h S hc with hin | hout
  · left
    intro v hv
    by_contra hn
    obtain ⟨u, hu, hnu⟩ := hit hr hd (p := fun j => j ∉ S)
      (fun i => not_congr (step i)) ⟨v,hv⟩ hn
    exact hnu (hin _ hu)
  · right
    intro v hv hn
    obtain ⟨u, hu, hnu⟩ := hit hr hd (p := fun j => j ∈ S) step ⟨v,hv⟩ hn
    exact hout _ hu hnu

variable [Fintype V]

private theorem delta_sum (σ : Equiv.Perm U) (f : V → V → ℚ) :
    ∑ i, ∑ j, f i j * arcs σ (i,j) = ∑ i : U, f i (σ i) := by
  simp only [arcs, mul_sum]
  rw [show (∑ i, ∑ j, ∑ k : U, f i j * (if i = (k : V) ∧ j = (σ k : V) then 1 else 0)) =
      ∑ i, ∑ k : U, ∑ j, f i j * (if i = (k : V) ∧ j = (σ k : V) then 1 else 0) from
      sum_congr rfl fun _ _ => sum_comm, sum_comm]
  simp [ite_and]

theorem price_arcs (σ : Equiv.Perm U) (c : DirectedMetric V) :
    price c.cost (arcs σ) = cost c σ := delta_sum σ _

theorem mass_arcs (σ : Equiv.Perm U) : mass (arcs σ) = U.card := by
  unfold mass price
  rw [delta_sum]
  simp

theorem balance_arcs (σ : Equiv.Perm U) (v : V) : div (arcs σ) v = 0 := by
  unfold div
  rw [sub_eq_zero]
  have ho := delta_sum σ (fun i _ => if i = v then 1 else 0)
  have hi := delta_sum σ (fun _ j => if j = v then 1 else 0)
  rw [Equiv.sum_comp σ (fun i : U => if (i : V) = v then (1 : ℚ) else 0)] at hi
  simpa using ho.trans hi.symm

private theorem eq_closed {x : Amount V} (hx : Multiplicities x)
    (hb : ∀ v, div x v = 0) {S : Finset V} (hz : incoming x S ≤ 0) : Closed S x := by
  have edge (i : V) (hi : i ∈ S) (j : V) (hj : j ∉ S) : x (i,j) ≤ 0 ∧ x (j,i) ≤ 0 := by
    have hm : j ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _, hj⟩
    constructor
    · have h := (cut_balance hb S).le.trans hz
      apply le_trans _ h
      exact (single_le_sum (f := fun t => x (i,t)) (fun _ _ => hx.nonneg _) hm).trans
        (single_le_sum (fun _ _ => sum_nonneg fun _ _ => hx.nonneg _) hi)
    · apply le_trans _ hz
      exact (single_le_sum (f := fun t => x (t,i)) (fun _ _ => hx.nonneg _) hm).trans
        (single_le_sum (fun _ _ => sum_nonneg fun _ _ => hx.nonneg _) hi)
  intro i j h
  exact ⟨fun hi => by_contra fun hj => h.not_ge (edge i hi j hj).1,
    fun hj => by_contra fun hi => h.not_ge (edge j hj i hi).2⟩

theorem Linked.incoming_pos {x : Amount V} (h : Linked univ x) (hx : Multiplicities x)
    (hb : ∀ v, div x v = 0) (S : Finset V) (hs : S.Nonempty) (hp : S ≠ univ) :
    0 < incoming x S := by
  by_contra! hz
  rcases h S (eq_closed hx hb hz) with hin | hout
  · exact hp (Subset.antisymm (subset_univ _) fun v hv => hin v hv)
  · obtain ⟨v, hv⟩ := hs
    exact hout v (mem_univ _) hv

end ATSP.Cover
