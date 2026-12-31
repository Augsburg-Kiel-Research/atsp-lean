/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Gates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Successive stages on a labelled portion of an arc

The portion passes through one stage at a time. At a bypass the two
wires meet at a private conservation vertex. At a selection the incoming
and outgoing wires need not use the same gate. In particular, a reserved
lower label can enter the outside gate and leave the private gate.
-/

@[expose] public section
namespace ATSP.Network.Stages
open Finset
variable {V A G : Type*} {m : ℕ}

abbrev Place (V A : Type*) (m : ℕ) := V ⊕ (A × Fin m)
abbrev Link (A : Type*) (m : ℕ) := A × Fin (m+1)
abbrev Action (G : Type*) := Option (G × G)
abbrev Ports (V A G : Type*) (m : ℕ) := Place V A m ⊕ G

structure Line (V A G : Type*) (m : ℕ) where
  arc : A → V × V
  amount : A → ℚ
  action : A → Fin m → Action G

namespace Line
variable (L : Line V A G m)

def tap (a : A) (i : Fin m) (b : Bool) : Ports V A G m :=
  match L.action a i with
  | none => .inl (.inr (a,i))
  | some p => .inr (if b then p.2 else p.1)

def wire (e : Link A m) : Ports V A G m × Ports V A G m :=
  (Fin.cases (.inl (.inl (L.arc e.1).1)) (fun i => L.tap e.1 i true) e.2,
   Fin.lastCases (.inl (.inl (L.arc e.1).2)) (fun i => L.tap e.1 i false) e.2)

def mass (e : Link A m) : ℚ := L.amount e.1

theorem after (a : A) (i : Fin m) : (L.wire (a,i.succ)).1 = L.tap a i true := by
  simp [wire]

theorem before (a : A) (i : Fin m) : (L.wire (a,i.castSucc)).2 = L.tap a i false := by
  simp [wire]

theorem start (a : A) : (L.wire (a,0)).1 = .inl (.inl (L.arc a).1) := by
  simp [wire]

theorem stop (a : A) : (L.wire (a,Fin.last m)).2 = .inl (.inl (L.arc a).2) := by
  simp [wire]

theorem telescope (a : A) (π : Ports V A G m → ℚ) :
    ∑ k, L.amount a * (π (L.wire (a,k)).1 - π (L.wire (a,k)).2) =
      L.amount a * (π (.inl (.inl (L.arc a).1)) - π (.inl (.inl (L.arc a).2))) +
        ∑ i, L.amount a * (π (L.tap a i true) - π (L.tap a i false)) := by
  simp only [mul_sub,sum_sub_distrib]
  rw [Fin.sum_univ_succ (fun k => L.amount a * π (L.wire (a,k)).1),
    Fin.sum_univ_castSucc (fun k => L.amount a * π (L.wire (a,k)).2)]
  simp only [start,stop,before,after]
  ring

def assign (b : Bool) (w : G → ℚ) (a : A) (i : Fin m) : ℚ :=
  match L.action a i with
  | none => 0
  | some p => w (if b then p.2 else p.1)

theorem tap_difference (a : A) (i : Fin m) (π : Ports V A G m → ℚ) :
    π (L.tap a i true) - π (L.tap a i false) =
    L.assign true (π ∘ Sum.inr) a i - L.assign false (π ∘ Sum.inr) a i := by
  simp only [tap,assign]
  cases L.action a i <;> simp

variable [Fintype A] [Fintype G]

def Loads (t : G → ℚ) : Prop :=
  ∀ (b : Bool) (w : G → ℚ), ∑ a, ∑ i, L.amount a * L.assign b w a i = ∑ g, t g * w g

theorem balance {t : G → ℚ} (flow : Circulation L.arc L.amount) (loads : L.Loads t) :
    Circulation L.wire L.mass := by
  intro π
  rw [net,Fintype.sum_prod_type]
  simp only [mass,telescope,tap_difference]
  simp only [mul_sub,sum_sub_distrib,sum_add_distrib]
  have h := flow (fun v => π (.inl (.inl v)))
  simp only [net,mul_sub,sum_sub_distrib] at h
  rw [h,loads true,loads false]
  ring

theorem stock [DecidableEq G] {t : G → ℚ} (loads : L.Loads t) (g : G) :
    throughput (fun e => (L.wire e).1) L.mass g = t g := by
  let w := fun k : G => if k = g then (1:ℚ) else 0
  let π := Sum.elim (fun _ : Place V A m => (0:ℚ)) w
  have eq (a : A) (i : Fin m) : π (L.tap a i true) = L.assign true w a i := by
    unfold tap assign
    cases L.action a i <;> rfl
  change (∑ e, L.mass e * π (L.wire e).1) = t g
  rw [Fintype.sum_prod_type]
  have zero (a : A) : π (L.wire (a,0)).1 = 0 := by rw [start]; rfl
  simp only [mass,Fin.sum_univ_succ,zero,mul_zero,zero_add,after,eq]
  rw [loads true w]
  simp [w,mul_ite]

def gates [DecidableEq G] {t : G → ℚ} {fixed : G → Bool}
    (flow : Circulation L.arc L.amount) (loads : L.Loads t)
    (nn : ∀ a, 0 ≤ L.amount a) (bounds : ∀ g, 0 ≤ t g ∧ t g ≤ 1)
    (unit : ∀ g, fixed g = true → t g = 1) : Gates (Place V A m) (Link A m) G where
  wire := L.wire
  amount := L.mass
  fixed := fixed
  load := t
  nn := fun e => nn e.1
  load_nn := fun g => (bounds g).1
  load_le := fun g => (bounds g).2
  unit := unit
  stock := L.stock loads
  conserved := L.balance flow loads

end Line
end ATSP.Network.Stages
