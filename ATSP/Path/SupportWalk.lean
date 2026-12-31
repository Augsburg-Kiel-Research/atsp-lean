/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Euler
public import Mathlib.Data.List.Chain
public import Mathlib.Logic.Relation
import CslibFrontier.Foundations.Data.Rat.ClearDenom
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-! # Attainment of support distances

Paths are lists of destinations, as in the directed Euler construction.
A common denominator is used only to establish existence of minima.
-/

@[expose] public section
namespace ATSP.Path
open Finset Network

variable {V : Type*}

def SupportWalk (x : Amount V) (s t : V) (l : List V) : Prop :=
  (s :: l).IsChain (fun i j => 0 < x (i,j)) ∧ finish s l = t

theorem SupportWalk.append {x : Amount V} {s t u : V} {l m : List V}
    (h : SupportWalk x s t l) (k : SupportWalk x t u m) :
    SupportWalk x s u (l ++ m) := by
  induction l generalizing s with
  | nil =>
    have e : s = t := h.2
    exact e.symm ▸ k
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.isChain_cons_cons.mp h.1
    have H := ih (s := i) ⟨hl,h.2⟩
    exact ⟨List.isChain_cons_cons.mpr ⟨hi,H.1⟩,H.2⟩

theorem SupportWalk.charge_append {x : Amount V} {s t : V} {l : List V}
    (h : SupportWalk x s t l) (c : V → V → ℚ) (m : List V) :
    charge c s (l ++ m) = charge c s l + charge c t m := by
  induction l generalizing s with
  | nil =>
    have e : s = t := h.2
    simp [charge,e]
  | cons i l ih =>
    have H : SupportWalk x i t l := ⟨(List.isChain_cons_cons.mp h.1).2,h.2⟩
    simp only [List.cons_append,charge,ih H,add_assoc]

theorem exists_supportWalk {x : Amount V} {s t : V}
    (h : Relation.ReflTransGen (fun i j => 0 < x (i,j)) s t) :
    ∃ l, SupportWalk x s t l := by
  induction h with
  | refl => exact ⟨[],by simp [SupportWalk,finish]⟩
  | @tail b u _ hu ih =>
    obtain ⟨l,hl⟩ := ih
    have he : SupportWalk x b u [u] := by simp [SupportWalk,finish,hu]
    exact ⟨_,hl.append he⟩

theorem charge_nonneg {c : V → V → ℚ} (hn : ∀ u v, 0 ≤ c u v)
    (s : V) (l : List V) : 0 ≤ charge c s l := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons i l ih => exact add_nonneg (hn s i) (ih i)

variable [Fintype V]

theorem common_grid {c : V → V → ℚ} (hn : ∀ u v, 0 ≤ c u v) :
    ∃ d : ℚ, 0 < d ∧ ∀ s l, ∃ k : ℕ, d * charge c s l = k := by
  let D := ∏ e : V × V, (c e.1 e.2).den
  have hd : 0 < (D : ℚ) := Nat.cast_pos.mpr (prod_pos fun _ _ => Rat.pos _)
  have he (u v : V) : ∃ k : ℕ, (D : ℚ) * c u v = k := by
    have hdiv : (c u v).den ∣ D :=
      dvd_prod_of_mem (fun e : V × V => (c e.1 e.2).den) (mem_univ (u,v))
    obtain ⟨m,hm⟩ : ∃ m : ℤ, (D : ℚ) * c u v = m := ⟨_,Rat.clearDenom_entry hdiv⟩
    have hm' : (0 : ℚ) ≤ m := hm ▸ mul_nonneg hd.le (hn u v)
    have hm0 : 0 ≤ m := by exact_mod_cast hm'
    refine ⟨m.toNat,?_⟩
    rw [hm,← Int.cast_natCast,Int.toNat_of_nonneg hm0]
  refine ⟨D,hd,fun s l => ?_⟩
  induction l generalizing s with
  | nil => exact ⟨0,by simp [charge]⟩
  | cons i l ih =>
    obtain ⟨k,hk⟩ := ih i
    obtain ⟨j,hj⟩ := he s i
    exact ⟨j+k,by rw [charge,mul_add,hj,hk,Nat.cast_add]⟩

/-- A directed distance table with attaining internal walks for every
pair and with cost at most that of each supported single arc. -/
theorem support_distances (x : Amount V) (c : V → V → ℚ) (hn : ∀ u v, 0 ≤ c u v)
    (hsc : ∀ u v, Relation.ReflTransGen (fun i j => 0 < x (i,j)) u v) :
    ∃ (d : DirectedMetric V) (route : V → V → List V),
      (∀ i j, SupportWalk x i j (route i j)) ∧
      (∀ i j, charge c i (route i j) = d.cost i j) ∧
      (∀ i j l, SupportWalk x i j l → d.cost i j ≤ charge c i l) ∧
      (∀ i j, 0 < x (i,j) → d.cost i j ≤ c i j) := by
  classical
  obtain ⟨D,hD,grid⟩ := common_grid hn
  have opt (s t : V) : ∃ l, SupportWalk x s t l ∧
      ∀ m, SupportWalk x s t m → charge c s l ≤ charge c s m := by
    let P (k : ℕ) := ∃ l, SupportWalk x s t l ∧ D * charge c s l = k
    have hp : ∃ k, P k := by
      obtain ⟨l,hl⟩ := exists_supportWalk (hsc s t)
      obtain ⟨k,hk⟩ := grid s l
      exact ⟨k,l,hl,hk⟩
    obtain ⟨l,hl,hk⟩ := Nat.find_spec hp
    refine ⟨l,hl,fun m hm => ?_⟩
    obtain ⟨r,hr⟩ := grid s m
    apply (mul_le_mul_iff_right₀ hD).mp
    rw [hk,hr]
    exact Nat.cast_le.mpr (Nat.find_min' hp (m := r) ⟨m,hm,hr⟩)
  choose route hroute hmin using opt
  let d : DirectedMetric V :=
    { cost := fun i j => charge c i (route i j)
      nonneg := fun _ _ => charge_nonneg hn _ _
      diag := fun i => le_antisymm
        (hmin i i [] (by simp [SupportWalk,finish])) (charge_nonneg hn _ _)
      triangle := fun i j k => (hmin i k _ ((hroute i j).append (hroute j k))).trans_eq
        ((hroute i j).charge_append c (route j k)) }
  refine ⟨d,route,hroute,fun i j => rfl,hmin,fun i j hij => ?_⟩
  have h : SupportWalk x i j [j] := by simp [SupportWalk,finish,hij]
  exact (hmin i j [j] h).trans_eq (by simp [charge])

end ATSP.Path
