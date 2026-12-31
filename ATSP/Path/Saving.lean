/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Connector
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Savings from the middle walk (Lemma 17)

For each component, average the table inequality against each port law.
Choosing a pair maximizing the sum of the two arm costs eliminates the
cross terms. Eliminate this maximum locally before summing the estimates
for a maximum-coverage table path and for the joined path.
-/

@[expose] public section
namespace ATSP.Path
open Finset Prices

variable {V E F : Type*} [Fintype E] [Fintype F]

def arms (P : Ports V E) (Q : Ports V F) (d : DirectedMetric V) (u v : V) :=
  Q.mean (fun i => d.cost i u) + P.mean (d.cost v)

theorem arms_bound [Fintype V] (P : Ports V E) (Q : Ports V F) (d : DirectedMetric V)
    (K S : ℚ) (hk : 1 ≤ K)
    (hs : ∀ i j, K * d.cost i j - arms P Q d i j ≤ S) (u v : V) :
    (K - 1) * arms P Q d u v ≤ 2 * S + (between Q Q d.cost + between P P d.cost) := by
  obtain ⟨⟨a,b⟩,_,hm⟩ := exists_max_image univ (fun z : V × V => arms P Q d z.1 z.2)
    ⟨(u,v),mem_univ _⟩
  have h₁ := (Q.mono (f := fun i => K * d.cost i a - arms P Q d i a)
    (g := fun _ => S) (fun i => hs i a)).trans_eq (Q.const S)
  have h₂ := (P.mono (f := fun j => K * d.cost b j - arms P Q d b j)
    (g := fun _ => S) (fun j => hs b j)).trans_eq (P.const S)
  refine le_trans (mul_le_mul_of_nonneg_left (hm (u,v) (mem_univ _)) (sub_nonneg.mpr hk)) ?_
  have hcross : arms P Q d b a ≤ arms P Q d a b := hm (b,a) (mem_univ _)
  rw [between_comm Q Q,between]
  simp only [arms,Ports.add,Ports.sub,Ports.mul,Ports.const] at h₁ h₂ hcross ⊢
  linarith

variable [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}
variable {v : V} {d : Metrics x} {L : Fin 2 → List V}

noncomputable def reward (hx : PathFeasible s t x) (Y : Shore {s,t} → ℚ)
    (d : Metrics x) (K : ℚ) (m : Middle x v) :=
  (K + 1) * m.covers Y - m.tolls Y -
    arms (entryPorts hx v) (exitPorts hx v) (d v) m.start m.stop

structure Choice (T : Table x Y) (hx : PathFeasible s t x) (d : Metrics x) (K : ℚ)
    (extra chosen : Middle x v) : Prop where
  candidate : chosen = extra ∨ ∃ a, chosen = T.route v a
  table : ∀ a, reward hx Y d K (T.route v a) ≤ reward hx Y d K chosen
  joined : reward hx Y d K extra ≤ reward hx Y d K chosen

theorem Table.choose (T : Table x Y) (hx : PathFeasible s t x) (d : Metrics x) (K : ℚ)
    (extra : Middle x v) : ∃ chosen, Choice T hx d K extra chosen := by
  let f : Option (component x v × component x v) → Middle x v :=
    (Option.elim · extra (T.route v))
  obtain ⟨a,_,hm⟩ := exists_max_image univ (fun i => reward hx Y d K (f i)) ⟨none,mem_univ _⟩
  refine ⟨f a,?_,fun i => hm (some i) (mem_univ _),hm none (mem_univ _)⟩
  cases a with
  | none => exact Or.inl rfl
  | some i => exact Or.inr ⟨i,rfl⟩

variable {K : ℚ} {hx : PathFeasible s t x} {T : Table x Y} {a b : Middle x v}

theorem Table.estimate (T : Table x Y) (hd : Internal Y d) (hn : ∀ A, 0 ≤ Y A) (hk : 1 ≤ K)
    (v : V) (i : component x v × component x v) :
    K * (d v).cost i.1 i.2 ≤ K * (T.route v i).covers Y ∧
    K * (T.route v i).covers Y ≤ (K + 1) * (T.route v i).covers Y - (T.route v i).tolls Y := by
  obtain ⟨h₁,h₂⟩ := T.cost_bounds hd hn v i
  exact ⟨mul_le_mul_of_nonneg_left (h₁.trans h₂) (by linarith),by linarith⟩

theorem Choice.estimate (h : Choice T hx d K a b) (hd : Internal Y d)
    (hn : ∀ A, 0 ≤ Y A) (hk : 1 ≤ K) {m : Middle x v}
    (hm : reward hx Y d K m ≤ reward hx Y d K b) :
    (K - 1) * ((K + 1) * m.covers Y - m.tolls Y) ≤
      (K + 1) * reward hx Y d K b + (tails hx d v + heads hx d v) := by
  have hs (i j : component x v) :
      K * (d v).cost i j - arms (entryPorts hx v) (exitPorts hx v) (d v) i j ≤
        reward hx Y d K b := by
    refine le_trans ?_ (h.table (i,j))
    rw [reward,T.start,T.stop]
    obtain ⟨h₁,h₂⟩ := T.estimate hd hn hk v (i,j)
    exact sub_le_sub (h₁.trans h₂) le_rfl
  have he := arms_bound _ _ _ _ _ hk hs m.start m.stop
  rw [reward] at hm
  unfold tails heads
  linarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hk)]

end ATSP.Path
