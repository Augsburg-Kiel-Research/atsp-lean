/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Circuit
public import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inserting the central arcs

An endpoint of an ordinary wire is an ordinary vertex or a gate. Split every
gate into two vertices. Compulsory gates have unit lower and upper bounds,
and optional gates have lower bound zero. The input and output labels are
recovered separately after rounding. -/

@[expose] public section
noncomputable section
namespace ATSP.Network

open Finset
variable {U E G : Type*} [Fintype E] [Fintype G] [DecidableEq G]

def throughput (d : E → U ⊕ G) (x : E → ℚ) (g : G) : ℚ :=
  ∑ e, x e * (Sum.elim (fun _ => 0) (fun k => if k = g then 1 else 0) (d e))

def port (b : Bool) : U ⊕ G → U ⊕ (G × Bool) :=
  Sum.elim Sum.inl (fun g => .inr (g,b))

def insertGates (a : E → (U ⊕ G) × (U ⊕ G)) : E ⊕ G → (U ⊕ G × Bool) × (U ⊕ G × Bool) :=
  Sum.elim (fun e => (port true (a e).1,port false (a e).2))
    (fun g => (.inr (g,false),.inr (g,true)))

theorem through_cost (d : E → U ⊕ G) (x : E → ℚ) (w : G → ℚ) :
    ∑ e, x e * Sum.elim (fun _ => 0) w (d e) = ∑ g, throughput d x g * w g := by
  simp only [throughput,sum_mul]
  rw [sum_comm (s := (univ : Finset G))]
  apply sum_congr rfl
  intro e _
  cases d e <;> simp [mul_ite,ite_mul]

variable {a : E → (U ⊕ G) × (U ⊕ G)} {x : E → ℚ} {t : G → ℚ}

/-- Balancing the unexpanded network and prescribing the throughput on
one side suffices. -/
theorem insert_balanced (hc : Circulation a x)
    (ht : ∀ g, throughput (fun e => (a e).1) x g = t g) :
    Circulation (insertGates a) (Sum.elim x t) := by
  intro π
  let δ (g : G) := π (.inr (g,true)) - π (.inr (g,false))
  have he (e : E) :
      π (port true (a e).1) - π (port false (a e).2) =
        ((π ∘ port false) (a e).1 - (π ∘ port false) (a e).2) +
          Sum.elim (fun _ => 0) δ (a e).1 := by
    cases (a e).1 <;> simp [port,δ]
  unfold net
  rw [Fintype.sum_sum_type]
  simp only [insertGates,Sum.elim_inl,Sum.elim_inr,he,mul_add,sum_add_distrib]
  have h := hc (π ∘ port false)
  unfold net at h
  rw [h,zero_add,through_cost (fun e => (a e).1) x δ]
  simp only [ht,δ,mul_sub,sum_sub_distrib]
  ring

theorem gate_in (h : Circulation (insertGates a) (Sum.elim x t)) (g : G) :
    throughput (fun e => (a e).2) x g = t g := by
  let π : U ⊕ G × Bool → ℚ :=
    Sum.elim (fun _ => 0) (fun p => if p.2 = false ∧ p.1 = g then 1 else 0)
  have he (v : U ⊕ G) : π (port true v) = 0 := by cases v <;> simp [π,port]
  have he' (v : U ⊕ G) :
      π (port false v) = Sum.elim (fun _ => 0) (fun k => if k = g then 1 else 0) v := by
    cases v <;> simp [π,port]
  have hz := h π
  rw [net,Fintype.sum_sum_type] at hz
  simp only [insertGates,Sum.elim_inl,Sum.elim_inr,he,he',zero_sub,mul_neg,sum_neg_distrib] at hz
  have hc : ∑ k, t k * (π (.inr (k,false)) - π (.inr (k,true))) = t g := by
    simp [π,mul_ite]
  rw [hc] at hz
  exact (neg_add_eq_zero.mp hz)

theorem gate_out (h : Circulation (insertGates a) (Sum.elim x t)) (g : G) :
    throughput (fun e => (a e).1) x g = t g := by
  let π : U ⊕ G × Bool → ℚ :=
    Sum.elim (fun _ => 0) (fun p => if p.2 = true ∧ p.1 = g then 1 else 0)
  have he (v : U ⊕ G) : π (port false v) = 0 := by cases v <;> simp [π,port]
  have he' (v : U ⊕ G) :
      π (port true v) = Sum.elim (fun _ => 0) (fun k => if k = g then 1 else 0) v := by
    cases v <;> simp [π,port]
  have hz := h π
  rw [net,Fintype.sum_sum_type] at hz
  simp only [insertGates,Sum.elim_inl,Sum.elim_inr,he,he',sub_zero] at hz
  have hc : ∑ k, t k * (π (.inr (k,false)) - π (.inr (k,true))) = -t g := by
    simp [π,mul_ite]
  rw [hc,← sub_eq_add_neg,sub_eq_zero] at hz
  exact hz


omit [Fintype G] in
theorem throughput_eq [DecidableEq U] (d : E → U ⊕ G) (x : E → ℚ) (g : G) :
    throughput d x g = ∑ e with d e = .inr g, x e := by
  rw [throughput,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  cases d e <;> simp [mul_ite]

omit [Fintype G] in
theorem used_label (d : E → U ⊕ G) (hz : ∀ i, ∃ k : ℕ, x i = k) {g : G}
    (hu : throughput d x g ≤ 1) (hp : 0 < throughput d x g) :
    ∃ i, d i = .inr g ∧ x i = 1 ∧ ∀ j, d j = .inr g → x j ≠ 0 → j = i := by
  classical
  rw [throughput_eq] at hu hp
  let S := univ.filter (fun i => d i = .inr g)
  have nn (e : E) : 0 ≤ x e := by
    obtain ⟨k,hk⟩ := hz e
    rw [hk]
    exact Nat.cast_nonneg _
  have ge (e : E) (he : x e ≠ 0) : 1 ≤ x e := by
    obtain ⟨k,hk⟩ := hz e
    rw [hk] at he ⊢
    have hk' : k ≠ 0 := by rintro rfl; simp at he
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk'
  obtain ⟨i,hi,hi'⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  have one := le_antisymm ((single_le_sum (f := x) (fun e _ => nn e) hi).trans hu) (ge i hi')
  refine ⟨i,(mem_filter.mp hi).2,one,?_⟩
  intro j hj hn
  by_contra he
  have hj' : j ∈ S.erase i := mem_erase.mpr ⟨he,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have low := (ge j hn).trans (single_le_sum (f := x) (fun e _ => nn e) hj')
  have eq : ∑ k ∈ S.erase i, x k + x i = ∑ k ∈ S, x k := sum_erase_add _ _ hi
  linarith only [low,eq,one,hu]

structure Gates (U E G : Type*) [Fintype E] [DecidableEq G] where
  wire : E → (U ⊕ G) × (U ⊕ G)
  amount : E → ℚ
  fixed : G → Bool
  load : G → ℚ
  nn : ∀ i, 0 ≤ amount i
  load_nn : ∀ g, 0 ≤ load g
  load_le : ∀ g, load g ≤ 1
  unit : ∀ g, fixed g = true → load g = 1
  stock : ∀ g, throughput (fun e => (wire e).1) amount g = load g
  conserved : Circulation wire amount

namespace Gates

def circuit (A : Gates U E G) (wireCost : E → ℚ) (gateCost : G → ℚ) :
    Circuit (U ⊕ G × Bool) (E ⊕ G) where
  edge := insertGates A.wire
  low := Sum.elim (fun _ => 0) fun g => if A.fixed g then 1 else 0
  high := Sum.elim (fun e => ⌈A.amount e⌉) (fun _ => 1)
  toll := Sum.elim wireCost gateCost
  mass := Sum.elim A.amount A.load
  balanced := insert_balanced A.conserved A.stock
  low_nn := by rintro (e|g) <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> first | exact le_rfl | split <;> decide
  range := by
    rintro (e|g)
    · simpa only [Sum.elim_inl,Int.cast_zero] using And.intro (A.nn e) (Int.le_ceil (A.amount e))
    · by_cases hf : A.fixed g = true
      · simp [hf,A.unit _ hf]
      · simpa [hf] using And.intro (A.load_nn g) (A.load_le g)

theorem bill (A : Gates U E G) (u : E → ℚ) (v : G → ℚ) :
    (A.circuit u v).bill (A.circuit u v).mass =
      (∑ e, u e * A.amount e) + ∑ g, v g * A.load g := by
  simp [Circuit.bill,circuit,Fintype.sum_sum_type]

variable {A : Gates U E G} {u : E → ℚ} {v : G → ℚ} {z : E ⊕ G → ℚ}

theorem labels (h : (A.circuit u v).Rounding z) (g : G) :
    (A.fixed g = true → z (.inr g) = 1) ∧
    throughput (fun e => (A.wire e).2) (z ∘ Sum.inl) g = z (.inr g) ∧
    throughput (fun e => (A.wire e).1) (z ∘ Sum.inl) g = z (.inr g) ∧
    z (.inr g) ≤ 1 := by
  have hb := h.range (.inr g)
  simp only [circuit,Sum.elim_inr,Int.cast_one] at hb
  have he : Circulation (insertGates A.wire) (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
    rw [show Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z from funext (by rintro (e|g) <;> rfl)]
    exact h.conserved
  refine ⟨fun hf => le_antisymm hb.2 ?_,gate_in he g,gate_out he g,hb.2⟩
  simpa [hf] using hb.1

theorem positive (h : (A.circuit u v).Rounding z) {e : E} (he : z (.inl e) ≠ 0) :
    0 < A.amount e := by
  rcases (A.nn e).eq_or_lt with hz|hp
  · have hb := h.range (.inl e)
    simp [circuit,← hz] at hb
    exact (he (le_antisymm hb.2 hb.1)).elim
  · exact hp

end Gates
end ATSP.Network
