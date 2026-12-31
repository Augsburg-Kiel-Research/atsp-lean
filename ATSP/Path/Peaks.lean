/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Backwards
public import ATSP.Path.Ranges
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # Arm maxima and the fixed context of the next return -/

@[expose] public section
namespace ATSP.Path
open Finset Prices

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V} {v : V} {hx : PathFeasible s t x}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}
variable {d : Metrics x} {K : ℚ} {F G : V → ℚ} {C : Chain hx R}

def Peak {I : Type*} (f : I → ℚ) (a : ℚ) := (∀ i, f i ≤ a) ∧ ∃ i, f i = a

theorem peak {I : Type*} [Fintype I] (ne : Nonempty I) (f : I → ℚ) : ∃ a, Peak f a := by
  obtain ⟨i,_,hm⟩ := exists_max_image univ f univ_nonempty
  exact ⟨_,fun j => hm j (mem_univ _),i,rfl⟩

structure Peaks (hx : PathFeasible s t x) (d : Metrics x) (F G : V → ℚ) : Prop where
  exit : ∀ v, Peak (fun i => (exitPorts hx v).mean (fun u => (d v).cost u i)) (F v)
  entry : ∀ v, Peak (fun i => (entryPorts hx v).mean ((d v).cost i)) (G v)

theorem peaks_exist (hx : PathFeasible s t x) (d : Metrics x) : ∃ F G, Peaks hx d F G := by
  have ne (v : V) : Nonempty (component x v) := ⟨v,self_component x v⟩
  choose F hf using fun v => peak (ne v) (fun i => (exitPorts hx v).mean (fun u => (d v).cost u i))
  choose G hg using fun v => peak (ne v) (fun i => (entryPorts hx v).mean ((d v).cost i))
  exact ⟨F,G,hf,hg⟩

theorem Table.geometry (T : Table x Y) (hd : Internal Y d) (hn : ∀ A, 0 ≤ Y A)
    (v : V) (i j : component x v) :
    (d v).cost i j + halfPrice Y i.val + halfPrice Y j.val ≤ T.diameter v := by
  have he := T.bound v (i,j)
  rw [T.coverage_eq hn] at he
  exact le_trans (add_le_add_left (add_le_add_left (T.cost_bounds hd hn v (i,j)).1 _) _) he

theorem Table.short (T : Table x Y) (hd : Internal Y d) (hn : ∀ A, 0 ≤ Y A)
    (v : V) (i j : component x v) : (d v).cost i j ≤ T.diameter v := by
  obtain ⟨a,b⟩ := T.cost_bounds hd hn v (i,j)
  exact (a.trans b).trans (T.bound v (i,j))

theorem Peaks.entry_bound (peaks : Peaks hx d F G) (T : Table x Y)
    (hd : Internal Y d) (hn : ∀ A, 0 ≤ Y A) (v : V) : G v ≤ T.diameter v := by
  obtain ⟨i,hi⟩ := (peaks.entry v).2
  exact hi.symm.trans_le ((entryPorts hx v).mean_le (T.short hd hn v i))

theorem Chain.pair_mean (C : Chain hx R) (v : R) (g : component x (C.next v).val → ℚ) :
    (exitPorts hx v.val).trim.law.mean (fun a => g (C.pair v a).val.1) =
      (entryPorts hx (C.next v).val).mean g := by
  rw [← Ports.trim_mean (entryPorts hx (C.next v).val)]
  change (∑ a, (exitPorts hx v.val).trim.mass a * g (C.pair v a).val.1) =
    ∑ b, (entryPorts hx (C.next v).val).trim.mass b * g b.val.1
  rw [← Equiv.sum_comp (C.pair v)
    (fun b => (entryPorts hx (C.next v).val).trim.mass b * g b.val.1)]
  exact sum_congr rfl fun a _ => congrArg (· * g (C.pair v a).val.1) (C.matched v a).mass

theorem Backward.context_mean (B : Backward C Y d K G) (peaks : Peaks hx d F G) (v : R) :
    (exitPorts hx v.val).trim.law.mean (B.l v) ≤ 0 := by
  rw [B.fixed]
  unfold Chain.context
  by_cases ht : t ∈ component x v.val
  · simp only [ht,ite_true,Ports.const,le_refl]
  · simp only [ht,ite_false,Ports.sub,Ports.const]
    rw [C.pair_mean]
    exact sub_nonpos.mpr ((peaks.entry _).1 _)

theorem Backward.height_le (B : Backward C Y d K G) (peaks : Peaks hx d F G)
    (T : Table x Y) (hd : Internal Y d) (hn : ∀ A, 0 ≤ Y A) (v : R) (j : Exits hx v.val) :
    (B.trials v).height j ≤ T.diameter v.val + (T.diameter (C.next v).val - G (C.next v).val) := by
  refine (B.trials v).height_le (fun _ => half_nonneg hn _)
    (T.geometry hd hn v.val) (fun i => ?_) j
  rw [B.fixed,Chain.context]
  split
  · exact sub_nonneg.mpr (peaks.entry_bound T hd hn _)
  · exact sub_le_sub (T.short hd hn _ _ _) le_rfl

theorem Backward.average (B : Backward C Y d K G) (peaks : Peaks hx d F G)
    (hk : 0 ≤ K) (hn : ∀ A, 0 ≤ Y A) (v : R) :
    K * F v.val - G v.val - (B.trials v).saving ≤
      trialMean (exitPorts hx v.val).trim (d v.val) (B.l v) (B.trials v).b := by
  obtain ⟨i,hi⟩ := (peaks.exit v.val).2
  have h := (B.trials v).average hk (fun _ => half_nonneg hn _) i
  rw [← hi]
  rwa [Ports.trim_mean] at h

end ATSP.Path
