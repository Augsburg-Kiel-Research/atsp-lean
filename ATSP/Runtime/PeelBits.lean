/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PeelPieces
public import ATSP.Runtime.SupplyTime

/-! # A common denominator throughout the flow decomposition

Each update is subtraction of a current coordinate or a no-op. No
new denominator is necessary and each numerator gains at most one bit.
The initial product of denominators only appears in this size proof.
-/

set_option maxHeartbeats 850000
@[expose] public section
namespace ATSP.Runtime.Decompose
open ATSP.Local Finset
open ATSP.Runtime.Compact (Bits)

structure Scale (D k : ℕ) (u : ℚ) : Prop where
  positive : 0 < D
  small : D ≤ 2^k
  integral : ∃ a : ℤ, |a| ≤ ((2^k : ℕ) : ℤ) ∧ (a : ℚ) = D * u

variable {D k h : ℕ} {a b : ℚ}

theorem Scale.bits (ha : Scale D k a) : Bits a k := by
  obtain ⟨p,hp,he⟩ := ha.integral
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast ha.positive.ne'
  have e : a = (p : ℚ) / (D : ℤ) := by
    rw [Int.cast_natCast,eq_div_iff hd,he,mul_comm]
  rw [e]
  exact Bound.quotient_bits (by exact_mod_cast ha.positive) (by exact_mod_cast ha.small) hp

theorem Scale.mono (ha : Scale D k a) (hle : k ≤ h) : Scale D h a := by
  have hm := Nat.pow_le_pow_right (n := 2) (by decide) hle
  obtain ⟨p,hp,he⟩ := ha.integral
  exact ⟨ha.positive,ha.small.trans hm,p,hp.trans (Int.ofNat_le.mpr hm),he⟩

theorem Scale.sub (ha : Scale D k a) (hb : Scale D k b) : Scale D (k+1) (a-b) := by
  obtain ⟨p,hp,he⟩ := ha.integral
  obtain ⟨q,hq,hf⟩ := hb.integral
  refine ⟨ha.positive,(ha.mono (Nat.le_succ k)).small,p-q,?_,?_⟩
  · have hh := abs_sub p q
    rw [pow_succ,mul_two,Nat.cast_add]
    exact hh.trans (add_le_add hp hq)
  · rw [Int.cast_sub,he,hf,mul_sub]

variable {V : Type} [DecidableEq V] [Fintype V] {f : Amount V}
    {L : List V} {T : Finset V} {v : V} {p : Piece V} {m : ℚ}

def width (n k : ℕ) := k + k * (n*n)

structure Small (D k : ℕ) (f : Amount V) (m : ℚ) : Prop where
  flow : ∀ e, Scale D k (f e)
  demand : Scale D k m

omit [DecidableEq V] in
theorem start_small (f : Amount V) :
    ∃ D, Small D (width (Fintype.card V) (Optimize.width f)) f 1 := by
  let k := Optimize.width f
  let D := ∏ e, (f e).den
  have hd : 0 < D := prod_pos fun _ _ => Rat.den_pos _
  have hb : D ≤ 2^(k*(Fintype.card V * Fintype.card V)) := by
    calc
      D ≤ ∏ _e : V × V, (2:ℕ)^k :=
        prod_le_prod fun i _ => (Optimize.width_bits f i).2
      _ = _ := by rw [prod_const,card_univ,Fintype.card_prod,← pow_mul]
  have hw : D ≤ 2^width (Fintype.card V) k :=
    hb.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  refine ⟨D,fun e => ⟨hd,hw,Bound.scaled D (f e),Bound.scaled_bound hb
    (Optimize.width_bits f e),Bound.scaled_eq (dvd_prod_of_mem _ (mem_univ e))⟩,hd,hw,D,?_,?_⟩
  · rw [Int.abs_natCast]
    exact Int.ofNat_le.mpr hw
  · simp

omit [DecidableEq V] [Fintype V] in
theorem Small.grow (s : Small D k f m) (hk : k ≤ h) : Small D h f m :=
  ⟨fun e => (s.flow e).mono hk,s.demand.mono hk⟩

theorem Small.chosen (s : Small D k f m) (hp : (p.start :: p.tail).Nodup) :
    Scale D k (bottleneck f p m) := by
  rcases min_entry hp f m with he|⟨e,he⟩
  · rw [he]; exact s.demand
  · rw [he]; exact s.flow e

theorem Small.next (s : Small D k f m) (hp : (p.start :: p.tail).Nodup) :
    Small D (k+1) (f - bottleneck f p m • p.arcs) (m - bottleneck f p m) := by
  have ha := s.chosen hp
  refine ⟨fun e => ?_,s.demand.sub ha⟩
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,single hp]
  split
  · rw [mul_one]; exact (s.flow e).sub ha
  · rw [mul_zero,sub_zero]; exact (s.flow e).mono (Nat.le_succ _)

end ATSP.Runtime.Decompose
