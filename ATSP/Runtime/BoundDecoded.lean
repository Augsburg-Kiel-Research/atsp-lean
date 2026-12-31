/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoundPrograms
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Encoding the decoded heights, potentials and laminar prices -/

set_option synthInstance.maxSize 1024

@[expose] public section
namespace ATSP.Runtime.Bound
open Finset Matrix Compact Network.Portions
open ATSP.Prices.Compact (Point levels steps layer prices steps_le pool pool_le priced_mem)
open ATSP.Prices.Compact.TariffLP (Maximum unpack)

variable {V : Type*} [Fintype V] {k : ℕ} {p : Point V}

theorem level_bits (hh : ∀ t v, Bits (p.height t v) k) {t : V} {d : ℚ}
    (hd : d ∈ levels p t) : Bits d k := by
  rcases mem_insert.mp hd with rfl|hd
  · exact Bits.zero _
  obtain ⟨v,_,rfl⟩ := mem_image.mp hd
  exact hh t v

theorem delta_bits (hh : ∀ t v, Bits (p.height t v) k) {t : V} {d : ℚ}
    (hd : d ∈ levels p t) : Bits (delta (levels p t) d) (k+k+1) := by
  have hp := level_bits hh (t := t) (prev_mem (mem_insert_self _ _) d)
  rcases le_total 0 (d - prev (levels p t) d) with h|h
  · rw [delta,max_eq_right h]
    exact (level_bits hh hd).sub hp
  · rw [delta,max_eq_left h]; exact Bits.zero _

theorem sum_bits {I : Type*} (s : Finset I) (f : I → ℚ) (hf : ∀ i ∈ s, Bits (f i) k) :
    Bits (∑ i ∈ s, f i) ((k+1)*s.card) := by
  rw [← sum_attach]
  exact (Bits.sum s.attach (fun i => f i.val) (fun i => hf i.val i.property)).mono
    (by rw [card_attach])

def decodedLength (n k : ℕ) := ((k+k+1+1)*n+1)*n

variable [DecidableEq V] {B : Finset V} {b : V → ℚ} {c : DirectedMetric V}

theorem price_bits (hh : ∀ t v, Bits (p.height t v) k) (S : Prices.Shore B) :
    Bits (prices p B S) (decodedLength (Fintype.card V) k) := by
  have row (t) :
      Bits (∑ d ∈ steps p t, if layer p t d = S.val then delta (levels p t) d else 0)
        ((k+k+1+1)*Fintype.card V) := by
    refine (sum_bits (steps p t) _ (k := k+k+1) ?_).mono (Nat.mul_le_mul_left _ (steps_le p t))
    intro d hd
    split
    · exact delta_bits hh (mem_filter.mp hd).1
    · exact Bits.zero _
  exact (Bits.sum univ _ row).mono (by rw [card_univ]; exact le_rfl)

/-- The primal optimum and its entire price system use polynomial
binary lengths. Nonzero prices range over at most n² shores. -/
theorem priced (hb : ∀ i, Bits (b i) 0) (hc : ∀ i j, Bits (c.cost i j) k)
    (h : ∃ z, (Compact.initial B b).Feasible z) :
    let n := Fintype.card V
    let d := pricingLength n k (primalLength n 0)
    ∃ z, Optimal (Compact.initial B b) c z ∧ Common z (primalLength n 0) ∧
      ∃ w, Maximum B b (Prices.arcCost c) (project z) w ∧ Common w d ∧
        let p := unpack w
        Prices.System b (Prices.arcCost c) (project z) (prices p B) p.π ∧
        (pool p).card ≤ n^2 ∧
        (∀ S : Prices.Shore B, prices p B S ≠ 0 → S.val ∈ pool p) ∧
        (∀ v, Bits (p.π v) d) ∧
        (∀ S, Bits (prices p B S) (decodedLength n d)) := by
  obtain ⟨z,hz,hn,w,hw,hm⟩ := initial hb hc h
  exact ⟨z,hz,hn,w,hw,hm,hw.system hz.prices.toFeasible,pool_le _,fun _ => priced_mem,
    fun v => hm.bits _,price_bits (fun _ _ => hm.bits _)⟩

end ATSP.Runtime.Bound
