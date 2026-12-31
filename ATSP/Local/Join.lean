/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Pivot
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # Realizing joined scores on true support walks -/

@[expose] public section
namespace ATSP.Local
open Finset ATSP.Path Network Certificate.Tour Rank

variable {V : Type*} [DecidableEq V] {T : Finset V} {s t v : V}
    {x : Amount V} {A : Finset (Finset V)} {Y : A → ℚ} {l m : List V}

def score (Y : A → ℚ) (s : V) (l : List V) := B * weighted Y (see s l) - fare Y s l

theorem reverse_cost (Y : A → ℚ) (h : Route (rev x) T s t l) :
    ∃ m, Route x T t s m ∧ t :: m = (s :: l).reverse ∧ fare Y t m = fare Y s l := by
  induction l generalizing s with
  | nil =>
    have e : s = t := h.walk.2
    subst t
    exact ⟨[],⟨⟨List.isChain_singleton _,rfl⟩,by simp [h.start]⟩,rfl,rfl⟩
  | cons i l ih =>
    obtain ⟨m,hm,eq,hcost⟩ := ih h.tail
    have link : Route x T i s [s] :=
      ⟨⟨List.isChain_cons_cons.mpr ⟨h.walk.1.rel,List.isChain_singleton _⟩,rfl⟩,
        by simp [h.start,h.tail.start]⟩
    refine ⟨_,hm.append link,?_,?_⟩
    · simp only [← List.cons_append,eq,List.reverse_cons]
    · unfold fare at *
      rw [hm.walk.charge_append,Network.charge,Network.charge,Network.charge,hcost,
        tariff_symm Y i s,add_zero,add_comm]

theorem reverse_score (Y : A → ℚ) (h : Route (rev x) T s t l) :
    ∃ m, Route x T t s m ∧ score Y t m = score Y s l := by
  obtain ⟨m,hm,eq,hcost⟩ := reverse_cost Y h
  have he : see t m = see s l := by
    funext R
    simp only [see,hit,eq,List.toFinset_reverse]
  exact ⟨m,hm,by rw [score,score,hcost,he]⟩

theorem path_union (h : Route x T s v l) (m : List V) :
    see s (l ++ m) = united (see s l) (see v m) := by
  have mem : v ∈ (s :: l).toFinset := List.mem_toFinset.mpr (List.mem_of_getLast? h.last)
  have he : (s :: (l ++ m)).toFinset = (s :: l).toFinset ∪ (v :: m).toFinset := by
    rw [← List.cons_append,List.toFinset_append,show (v :: m).toFinset = insert v m.toFinset from List.toFinset_cons]
    ext i
    simp only [mem_union,mem_insert]
    constructor
    · exact fun a => a.imp_right (.inr ·)
    · rintro (a | rfl | b)
      · exact .inl a
      · exact .inl mem
      · exact .inr b
  funext R
  simp only [see,united,hit,he,disjoint_union_left]
  by_cases a : Disjoint (s :: l).toFinset R <;> by_cases b : Disjoint (v :: m).toFinset R <;>
    simp only [a,b,and_true,and_false,ite_true,ite_false] <;> norm_num

theorem join (Y : A → ℚ) (p : Route x T s v l) (q : Route (rev x) T t v m) :
    ∃ r, Route x T s t r ∧ score Y s r = joined Y (see s l) (see t m)
      (fare Y s l) (fare Y t m) := by
  obtain ⟨w,hw,eq,hcost⟩ := reverse_cost Y q
  have he : see v w = see t m := by
    funext R
    simp only [see,hit,eq,List.toFinset_reverse]
  refine ⟨_,p.append hw,?_⟩
  unfold score joined fare
  rw [path_union p,he,p.walk.charge_append]
  unfold fare at hcost
  rw [hcost]

theorem join_reversed (Y : A → ℚ) (p : Route (rev x) T s v l) (q : Route x T t v m) :
    ∃ r, Route x T t s r ∧ score Y t r = joined Y (see s l) (see t m)
      (fare Y s l) (fare Y t m) := by
  rw [joined_comm]
  exact join Y q p

theorem table (hs : Shores x T A) (strong : Prices.Strong x T) (hi : s ∈ T) (hj : t ∈ T) :
    ∃ l, Legal x T t A s l := by
  obtain ⟨l,hl⟩ := route_of_reach hi (strong _ hi _ hj)
  obtain ⟨q,hq,nd,once,_⟩ := repair hs hl
  exact ⟨q,hq,nd,once⟩

theorem Legal.score_le (hy : ∀ R, 0 ≤ Y R) (h : Legal x T t A s l) :
    K * fare Y s l ≤ score Y s l := by
  have nn : 0 ≤ weighted Y (central t) :=
    sum_nonneg fun _ _ => mul_nonneg (hy _) (by unfold central; split <;> simp)
  have le := h.price hy
  unfold score B K
  linarith only [nn,le]

end ATSP.Local
