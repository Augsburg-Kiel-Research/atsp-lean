/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Portions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous choices on a label

At one stage the selections take an initial and a final part of the
amount. The two parts can prescribe different ordered pairs of gates.
The points in between bypass the stage. -/

@[expose] public section
namespace ATSP.Network.Portions
open Finset Stages
variable {V G : Type*} {x : Amount V} {C : Finset ℚ}

structure Bands (G : Type*) where
  p : ℚ
  q : ℚ
  first : G × G
  last : G × G

namespace Bands
variable {b : Bands G} {r : ℚ}

def Fits (b : Bands G) (r : ℚ) : Prop := 0 ≤ b.p ∧ 0 ≤ b.q ∧ b.p + b.q ≤ r

def Known (b : Bands G) (r : ℚ) (C : Finset ℚ) : Prop :=
  b.p ∈ C ∧ r - b.q ∈ C

def useAt (b : Bands G) (r t : ℚ) : Action G :=
  if t ≤ b.p then some b.first else if r - b.q < t then some b.last else none

def eval (b : Bands G) (w : G × G → ℚ) := b.p * w b.first + b.q * w b.last

def applyAt (w : G × G → ℚ) : Action G → ℚ
  | none => 0
  | some p => w p

theorem used (b : Bands G) {t : ℚ} (ht : 0 < t) (hu : t ≤ r)
    {p : G × G} (h : b.useAt r t = some p) :
    (0 < b.p ∧ p = b.first ∧ t ≤ b.p) ∨ (0 < b.q ∧ p = b.last ∧ r - b.q < t) := by
  unfold useAt at h
  split_ifs at h with hl hr
  · exact .inl ⟨ht.trans_le hl,(Option.some.inj h).symm,hl⟩
  · exact .inr ⟨by linarith,(Option.some.inj h).symm,hr⟩

theorem recover (hf : b.Fits r) (t : ℚ) (w : G × G → ℚ) :
    applyAt w (b.useAt r t) =
      (if t ≤ b.p then 1 else 0) * w b.first +
        (1 - if t ≤ r - b.q then 1 else 0) * w b.last := by
  unfold useAt Fits at *
  split_ifs <;> simp [applyAt]
  all_goals exfalso; linarith

theorem sum (hc : 0 ∈ C) {e : V × V} (hx : x e ∈ C) (hf : b.Fits (x e))
    (hk : b.Known (x e) C) (w : G × G → ℚ) :
    ∑ i : C, portion C x (e,i) * applyAt w (b.useAt (x e) i) = b.eval w := by
  have hp := packet_prefix (x := x) (e := e) hc hk.1 hf.1 (by linarith [hf.2.1,hf.2.2])
  have hq := packet_prefix (x := x) (e := e) hc hk.2 (by linarith [hf.1,hf.2.2])
    (by linarith [hf.2.1])
  have hr := packet_prefix (x := x) (e := e) hc hx (by linarith [hf.1,hf.2.1,hf.2.2]) le_rfl
  have ht : ∑ i : C, portion C x (e,i) = x e := by
    refine Eq.trans ?_ hr
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i.val ≤ x e <;> simp [h,portion]
  simp only [recover hf, mul_add,← mul_assoc,mul_sub,mul_one,mul_ite,mul_zero,
    sum_add_distrib,← sum_mul,sum_sub_distrib,hp,hq,ht,eval]
  ring

end Bands

variable [Fintype V] {m : ℕ}

def cuts (x : Amount V) (b : (V × V) → Fin m → Bands G) : Finset ℚ :=
  insert 0 ((univ.image x) ∪
    (univ.image fun z : (V × V) × Fin m => (b z.1 z.2).p) ∪
    (univ.image fun z : (V × V) × Fin m => x z.1 - (b z.1 z.2).q))

theorem cuts_size (x : Amount V) (b : (V × V) → Fin m → Bands G) :
    (cuts x b).card ≤ 1 + Fintype.card V * Fintype.card V * (1 + 2 * m) := by
  unfold cuts
  refine (card_insert_le _ _).trans ?_
  have h := card_union_le (univ.image x)
    (univ.image fun z : (V × V) × Fin m => (b z.1 z.2).p)
  refine (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add (h.trans (Nat.add_le_add card_image_le card_image_le)) card_image_le)) _).trans ?_
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin]
  exact le_of_eq (by ring)

end ATSP.Network.Portions
