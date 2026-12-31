/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerCircuitEnds

/-! # Exact incidence numbers and tariff entries for each port -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.EulerCircuit
open ATSP.Machine Pricing Reach Scaled Deletion Prices.Compact

open Network EulerStack GateTape

namespace Task
variable (z : Task)

def limb (b : Bool) : Fin z.n → z.G → ℚ :=
  if b then Scaled.Ledger.exitCost z.a else Scaled.Ledger.entry z.a

def incidence (b : Bool) (d : ℕ) (v : Fin z.n) (a : z.net.port) : ℕ × ℚ :=
  (Sum.elim (fun _ => d) (fun k => (z.vIndex (.inr (k,b))).val) a,z.net.arm (z.limb b) v a)

def recover (a : z.net.port) (h : atGate key a ≠ none) : z.G := by
  cases a with
  | inl v => exact False.elim (h rfl)
  | inr k => exact k

theorem recover_eq (a : z.net.port) (h : atGate key a ≠ none) :
    a = .inr (z.recover a h) := by
  cases a with
  | inl v => exact False.elim (h rfl)
  | inr k => rfl

theorem recover_key (a : z.net.port) (h : atGate key a ≠ none) :
    (atGate key a).getD default = key (z.recover a h) := by
  conv_lhs => rw [z.recover_eq a h]
  rfl

end Task

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task}
    {k : ∀ t, (z t).G} {v : ∀ t, Fin (z t).n} {a : ∀ t, (z t).net.port} {d : Ω → ℕ}

theorem gate_number (h : Readable e z) (hk : Runs e (fun t => key (k t))) (b : Bool) :
    Runs e (fun t => ((z t).vIndex (.inr (k t,b))).val) :=
  h.sites.plus ((Runs.const ([false,true].idxOf b)).plus
    ((Runs.const 2).times (h.gate (k := k) hk)))

theorem limb_time (h : Readable e z) (hk : Runs e (fun t => key (k t)))
    (hv : Runs e (fun t => (v t).val)) (b : Bool) :
    Runs e (fun t => (z t).limb b (v t) (k t)) := by
  have ha := (h.site (i := fun t => (k t).1) hk.fst).snd.fst
  cases b
  · exact GateTape.lookup (i := fun t => (v t,(k t).2))
      (a := fun _ => side) (f := fun t => Function.uncurry ((z t).a (k t).1).enter)
      (fun _ => side_inj) ha.fst (hv.pair hk.snd)
  · exact GateTape.lookup (i := fun t => (v t,(k t).2))
      (a := fun _ => side) (f := fun t => Function.uncurry ((z t).a (k t).1).leave)
      (fun _ => side_inj) ha.snd.fst (hv.pair hk.snd)

theorem incidence_time (h : Readable e z) (ha : Runs e (fun t => atGate key (a t)))
    (hv : Runs e (fun t => (v t).val)) (hd : Runs e d) (b : Bool) :
    Runs e (fun t => (z t).incidence b (d t) (v t) (a t)) := by
  refine Runs.split (ha.equal (.const none)) ?_ ?_
  · apply ((hd.reindex Subtype.val).pair (.const 0)).congr
    intro t
    have hh := t.property
    change atGate key (a t.val) = none at hh
    cases he : a t.val with
    | inl u => rfl
    | inr k =>
      rw [he] at hh
      contradiction
  · let U := {t // atGate key (a t) ≠ none}
    let k := fun t : U => (z t).recover (a t) t.property
    have hk : Runs (fun t : U => e t) (fun t => key (k t)) :=
      ((ha.reindex Subtype.val).getD (.const default)).congr
        fun t => (z t).recover_key (a t) t.property
    have g : Readable (fun t : U => e t) (fun t => z t) := h.reindex Subtype.val
    apply ((gate_number (k := k) g hk b).pair
      (limb_time (k := k) (v := fun t => v t) g hk (hv.reindex Subtype.val) b)).congr
    intro t
    conv_rhs => rw [(z t.val).recover_eq (a t.val) t.property]
    rfl

end ATSP.Runtime.EulerCircuit
