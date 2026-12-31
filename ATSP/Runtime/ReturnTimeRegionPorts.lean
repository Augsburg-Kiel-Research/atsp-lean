/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRegionEnds
public import ATSP.Runtime.ReturnTimeRegionCodes

/-! # Regional solver. Exact incidence numbers and tariff entries for each port -/

set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Prices Scaled Deletion
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices HasOrder)

namespace Region

open Network EulerStack OptionGate

namespace Task
variable (z : Task)

def limb (b : Bool) : V z.n → z.G → ℚ :=
  if b then Scaled.Ledger.exitCost z.a else Scaled.Ledger.entry z.a

def incidence (b : Bool) (d : PlaceID) (v : V z.n) (a : z.net.port) : PostID × ℚ :=
  (Sum.elim (fun _ => ((some d,none) : PostID)) (fun k => ((none,some (key k,b)) : PostID)) a,z.net.arm (z.limb b) v a)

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
    {k : ∀ t, (z t).G} {v : ∀ t, V (z t).n} {a : ∀ t, (z t).net.port} {d : Ω → PlaceID}

theorem limb_time (h : Readable e z) (hk : Runs e (fun t => key (k t)))
    (hv : Runs e (fun t => vertex (z t).n (v t))) (b : Bool) :
    Runs e (fun t => (z t).limb b (v t) (k t)) := by
  have ha := (h.site (i := fun t => (k t).1) hk.fst).snd.fst
  cases b
  · exact GateTape.lookup (i := fun t => (v t,(k t).2))
      (a := fun _ => OptionGate.side) (f := fun t => Function.uncurry ((z t).a (k t).1).enter)
      (fun _ => OptionGate.side_inj) ha.fst (hv.pair hk.snd)
  · exact GateTape.lookup (i := fun t => (v t,(k t).2))
      (a := fun _ => OptionGate.side) (f := fun t => Function.uncurry ((z t).a (k t).1).leave)
      (fun _ => OptionGate.side_inj) ha.snd.fst (hv.pair hk.snd)

theorem incidence_time (h : Readable e z) (ha : Runs e (fun t => atGate key (a t)))
    (hv : Runs e (fun t => vertex (z t).n (v t))) (hd : Runs e d) (b : Bool) :
    Runs e (fun t => (z t).incidence b (d t) (v t) (a t)) := by
  refine Runs.split (ha.equal (.const none)) ?_ ?_
  · apply (((some_time (hd.reindex Subtype.val)).pair (.const none)).pair (.const 0)).congr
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
    apply (((Runs.const none).pair (some_time (hk.pair (.const b)))).pair
      (limb_time (k := k) (v := fun t => v t) g hk (hv.reindex Subtype.val) b)).congr
    intro t
    conv_rhs => rw [(z t.val).recover_eq (a t.val) t.property]
    rfl

end Region
end ATSP.Runtime.ReturnTime
