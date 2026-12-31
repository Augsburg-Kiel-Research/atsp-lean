/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.OneWay
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # The reversed trial construction in the original coordinates

Reversing the metric exchanges the two arms. We store the chosen walks in
their original direction. Thus the original table entries and their
diameters can be used without choosing new paths.
-/

@[expose] public section
namespace ATSP.Path
open Finset Prices Rank

theorem forward_choice {I : Type*} [Fintype I] (A : I → Type*) (ne : ∀ i, Nonempty (A i))
    (next : Equiv.Perm I) (rank : I → ℕ) (r : ∀ i, A i → A (next i) → Prop)
    (last : ∀ i, rank (next i) ≤ rank i → ∃ b, ∀ a, r i a b)
    (step : ∀ i a, ∃ b, r i a b) :
    ∃ a : ∀ i, A i, ∀ i, r i (a i) (a (next i)) := by
  classical
  suffices hh : ∀ S : Finset I, ∃ b : ∀ i, A i, ∀ i ∈ S,
      ∀ a, (rank i < rank (next i) → a = b i) → r i a (b (next i)) by
    obtain ⟨b,hb⟩ := hh univ
    exact ⟨b,fun i => hb i (mem_univ _) _ (fun _ => rfl)⟩
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    swap
    · exact ⟨fun i => Classical.choice (ne i),fun i hi => (h ⟨i,hi⟩).elim⟩
    obtain ⟨i,hi,hmax⟩ := exists_max_image S (fun j => rank (next j)) h
    obtain ⟨b,hb⟩ := ih _ (erase_ssubset hi)
    have one : ∃ v, ∀ a, (rank i < rank (next i) → a = b i) → r i a v := by
      rcases lt_or_ge (rank i) (rank (next i)) with ht|ht
      · obtain ⟨v,hv⟩ := step i (b i)
        exact ⟨v,fun _ ha => (ha ht).symm ▸ hv⟩
      obtain ⟨v,hv⟩ := last i ht
      exact ⟨v,fun a _ => hv a⟩
    obtain ⟨v,hv⟩ := one
    refine ⟨Function.update b (next i) v,fun j hj a ha => ?_⟩
    have same (h : rank j < rank (next j)) : a = b j := by
      have hn : j ≠ next i := fun e => h.not_ge ((congrArg rank e).symm ▸ hmax j hj)
      exact (ha h).trans (Function.update_of_ne hn _ _)
    by_cases he : j = i
    · subst j
      rw [Function.update_self]
      exact hv a same
    rw [Function.update_of_ne (next.injective.ne he)]
    exact hb j (mem_erase.mpr ⟨he,hj⟩) a same

variable {V E F : Type*}

def reverseMetric (d : DirectedMetric V) : DirectedMetric V where
  cost i j := d.cost j i
  nonneg i j := d.nonneg j i
  diag := d.diag
  triangle i j k := (d.triangle k j i).trans_eq (add_comm _ _)

theorem reverse_closed [Fintype E] [Fintype F] [DecidableEq V]
    (P : Ports V E) (Q : Ports V F) (x : Amount V) :
    closed Q P (rev x) = rev (closed P Q x) := by
  funext a
  rcases a with ⟨_|i,_|j⟩ <;> rfl

theorem reverse_price [Fintype V] (w : V → V → ℚ) (x : Amount V) :
    price (fun i j => w j i) (rev x) = price w x := by
  rw [price,price,sum_comm]
  rfl

variable [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V} {hx : PathFeasible s t x}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}
variable {d : Metrics x} {K : ℚ} {C : Chain hx R}

abbrev ForwardTrial (hx : PathFeasible s t x) (Y : Shore {s,t} → ℚ) (d : Metrics x)
    (K : ℚ) (F : V → ℚ) (v : V) (l : Entrances hx v → ℚ) :=
  Trials (entryPorts hx v).trim (reverseMetric (d v)) l (fun i => halfPrice Y i.val) K (F v)

noncomputable def Chain.backCost (_C : Chain hx R) (d : Metrics x) (F : V → ℚ)
    (v : R) (u : component x v.val) (a : Exits hx v.val) :=
  if t ∈ component x v.val then 0 else (d v.val).cost a.val.1 u - F v.val

structure Forward (C : Chain hx R) (Y : Shore {s,t} → ℚ) (d : Metrics x)
    (K : ℚ) (F : V → ℚ) where
  l : ∀ v : R, Entrances hx v.val → ℚ
  trials : ∀ v, ForwardTrial hx Y d K F v.val (l v)
  fixed : ∀ v a, l (C.next v) (C.pair v a) = C.backCost d F v (trials v).stop a

theorem forward_exists (C : Chain hx R) (Y : Shore {s,t} → ℚ) (d : Metrics x)
    (K : ℚ) (F : V → ℚ) : Nonempty (Forward C Y d K F) := by
  let A (v : R) := Σ l : Entrances hx v.val → ℚ, ForwardTrial hx Y d K F v.val l
  have tr (v : R) (l : Entrances hx v.val → ℚ) : Nonempty (ForwardTrial hx Y d K F v.val l) :=
    trials_exist _ _ _ _ _ _
  have ne (v : R) : Nonempty (A v) := ⟨0,Classical.choice (tr v 0)⟩
  let r (v : R) (a : A v) (b : A (C.next v)) :=
    ∀ j, b.1 (C.pair v j) = C.backCost d F v a.2.stop j
  have last (v : R) (h : (older x (C.next v).val).card ≤ (older x v.val).card) :
      ∃ b : A (C.next v), ∀ a, r v a b := by
    have ht : t ∈ component x v.val := by_contra fun hn => ((C.step v).strict hn).not_ge h
    exact ⟨⟨0,Classical.choice (tr _ 0)⟩,fun a j => by simp [Chain.backCost,ht]⟩
  have step (v : R) (a : A v) : ∃ b, r v a b := by
    let l := C.backCost d F v a.2.stop ∘ (C.pair v).symm
    refine ⟨⟨l,Classical.choice (tr _ l)⟩,fun j => ?_⟩
    simp [l]
  obtain ⟨a,ha⟩ := forward_choice A ne C.next (fun v => (older x v.val).card) r last step
  exact ⟨fun v => (a v).1,fun v => (a v).2,ha⟩

end ATSP.Path
