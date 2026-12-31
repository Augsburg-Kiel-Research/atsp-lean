/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Lattice

/-! # Two-phase traces through the deletion forest (Lemma 2)

Test a single monochromatic component of the realized graph. An event records
the presence of an end in that component. A child may have several such ends.
Only existence of a continuation within the component is required. -/

@[expose] public section
namespace ATSP.Attachment

/-- All four events refer to one component. The entering upper and leaving
lower stubs are exactly the attachments of Section 4. -/
structure Events where
  met : Prop
  lowerIn : Prop
  lowerOut : Prop
  upperIn : Prop

def Events.attached (p : Events) : Prop := p.lowerOut ∨ p.upperIn

structure Valid (p : Events) : Prop where
  follows : p.lowerIn → p.lowerOut
  covers : p.met → p.attached

variable {I : Type*} {p : Events} {q : I → Events}

/-- The wiring of a high node, or of the roots of a region. A child
lower output can meet the parent's gate, reach an exterior lower output,
or feed a later child. At the gate the realized middle walk provides
the required contact. Upper inputs are followed in the reverse order. -/
structure Wiring (p : Events) (q : I → Events) (f g : I → ℕ) : Prop where
  input : p.lowerIn → p.lowerOut ∨ ∃ i, (q i).lowerIn
  vertex : p.met → p.attached ∨ ∃ i, (q i).met
  forward : ∀ i, (q i).lowerOut →
    p.lowerOut ∨ ∃ j, f i < f j ∧ (q j).lowerIn
  backward : ∀ i, (q i).upperIn →
    p.attached ∨ ∃ j, g i < g j ∧ (q j).met

/-- A finite collection of steps with strictly increasing indices has to exit. -/
private theorem escape [Fintype I] (r : I → ℕ) (E : I → Prop) {P : Prop}
    (step : ∀ i, E i → P ∨ ∃ j, r i < r j ∧ E j) (start : ∃ i, E i) : P := by
  classical
  obtain ⟨i,hi⟩ := start
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image (Finset.univ.filter E) r
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  rcases step k (Finset.mem_filter.mp hk).2 with done|⟨j,hj,h⟩
  · exact done
  · exact (hj.not_ge (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).elim

/-- The order on upper ends may be different. The switch to the lower
phase is irrevocable, so there is no need for one common order. -/
theorem Wiring.compose [Fintype I] {f g : I → ℕ}
    (w : Wiring p q f g) (hq : ∀ i, Valid (q i)) : Valid p := by
  have move : (∃ i, (q i).lowerIn) → p.lowerOut :=
    escape f _ (fun i h => w.forward i ((hq i).follows h))
  have exit (i) (hi : (q i).lowerOut) : p.lowerOut := by
    rcases w.forward i hi with a|⟨j,_,hj⟩
    · exact a
    · exact move ⟨j,hj⟩
  refine ⟨fun h => (w.input h).elim id move, fun h => ?_⟩
  rcases w.vertex h with a|s
  · exact a
  refine escape g _ ?_ s
  intro i hi
  rcases (hq i).covers hi with l|u
  · exact .inl (.inl (exit i l))
  · exact w.backward i u

/-- Use one topological index at each rank. Reverse upper steps use its
complement. Both orders put strictly larger ranks after smaller ones. -/
def key (m r j : ℕ) : ℕ := r * (m + 1) + j

theorem key_lt {m r s j k : ℕ} (hj : j ≤ m) (h : r < s ∨ r = s ∧ j < k) :
    key m r j < key m s k := by
  unfold key
  rcases h with h|⟨rfl,h⟩
  · have hh := Nat.mul_le_mul_right (m + 1) h
    rw [Nat.succ_mul] at hh
    omega
  · omega

/-- Lexicographic progress at region roots, including a change of rank. -/
theorem roots [Fintype I] (hq : ∀ i, Valid (q i)) (r j : I → ℕ) (m : ℕ)
    (hj : ∀ i, j i ≤ m) (hit : Prop)
    (f : ∀ i, (q i).lowerOut → hit ∨
      ∃ k, (r i < r k ∨ r i = r k ∧ j i < j k) ∧ (q k).lowerIn)
    (g : ∀ i, (q i).upperIn → hit ∨
      ∃ k, (r i < r k ∨ r i = r k ∧ j k < j i) ∧ (q k).met)
    (start : ∃ i, (q i).met) : hit := by
  let root : Events := ⟨True,False,hit,hit⟩
  have w : Wiring root q (fun i => key m (r i) (j i)) (fun i => key m (r i) (m - j i)) := by
    refine ⟨False.elim,fun _ => .inr start, fun i h => ?_, fun i h => ?_⟩
    · rcases f i h with a|⟨k,hk,u⟩
      · exact .inl a
      · exact .inr ⟨k,key_lt (hj i) hk,u⟩
    · rcases g i h with a|⟨k,hk,u⟩
      · exact .inl (.inr a)
      refine .inr ⟨k,key_lt (Nat.sub_le m (j i)) ?_,u⟩
      have := hj i
      omega
  exact ((w.compose hq).covers trivial).elim id id

end ATSP.Attachment
