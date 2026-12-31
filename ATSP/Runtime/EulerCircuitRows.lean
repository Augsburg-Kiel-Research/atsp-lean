/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerCircuitNodes
public import ATSP.Runtime.EulerCircuitCapacity
public import ATSP.Runtime.AssignmentTimeFlow

/-! # Constructing the lower bound, residual capacity and toll of every arc -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.EulerCircuit
open ATSP.Machine Pricing Reach Scaled Deletion Prices.Compact

open Network Network.Stages GateTape

namespace Task
variable (z : Task)

abbrev row := FlowTape.row z.C z.vIndex
abbrev entry (a : z.A) := ((z.aIndex a).val,z.row a)

def toll (w : z.E) : ℚ :=
  if w.2.val = z.m then Sparse.edge z.p z.B w.1.1.1 w.1.1.2 else 0

theorem toll_eq (w : z.E) :
    z.toll w = charge (Sparse.edge z.p z.B) (z.net.left w) (z.net.leg w) := by
  by_cases he : w.2 = Layout.center z.m
  · have h : w.2.val = z.m := congrArg Fin.val he
    rw [toll,ite_eq_left h]
    simp [Scaled.Ledger.leg,Line.leg,he,Scaled.Ledger.left,Line.left,charge]
    rfl
  · have h : w.2.val ≠ z.m := fun h => he (Fin.ext h)
    simp [toll,h,Scaled.Ledger.leg,Line.leg,he,charge]

theorem wire_row (w : z.E) :
    ((z.start w).1,(z.stop w).1,0,(⌈z.net.line.amount w.1⌉.toNat : ℚ),
      z.toll w + (z.stop w).2 + (z.start w).2) = z.row (.inl w) := by
  rw [z.start_eq,z.stop_eq,z.toll_eq]
  change (_,_,_,_,_) = (_,_,((0 : ℤ) : ℚ),((⌈z.net.line.amount w.1⌉ - 0 : ℤ).toNat : ℚ),_)
  rw [Int.cast_zero,sub_zero]
  rfl

theorem gate_row (k : z.G) :
    ((z.vIndex (.inr (k,false))).val,(z.vIndex (.inr (k,true))).val,
      if k.2 = core (Fin z.n) then (1:ℚ) else 0,
      if k.2 = core (Fin z.n) then (0:ℚ) else 1,(z.a k.1).central k.2) = z.row (.inr k) := by
  change (_,_,_,_,_) = (_,_,(Int.cast (if decide (k.2 = core (Fin z.n)) then (1 : ℤ) else 0) : ℚ),
    ((1 - (if decide (k.2 = core (Fin z.n)) then 1 else 0) : ℤ).toNat : ℚ),(z.a k.1).central k.2)
  by_cases h : k.2 = core (Fin z.n) <;> simp only [h,decide_true,decide_false,ite_true,ite_false,
    Bool.false_eq_true,sub_self,sub_zero,Int.cast_zero,Int.cast_one,Int.toNat_zero,Int.toNat_one,
    Nat.cast_zero,Nat.cast_one] <;> rfl

end Task

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task} {w : ∀ t, (z t).E} {k : ∀ t, (z t).G}

theorem toll_time (h : Readable e z) (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => (z t).toll (w t)) := by
  have ht := Pricing.toll_time h.prices hw.fst.fst.fst hw.fst.fst.snd
  apply ((hw.snd.equal h.count).branch ht (.const 0)).congr
  intro t
  exact if_congr Iff.rfl ((Pricing.tollAt_eq _ _ (w t).1.1.1 (w t).1.1.2).trans
    (congrArg (fun c => c (w t).1.1.1 (w t).1.1.2) (Sparse.edge_eq _ _).symm)) rfl

theorem wire_entry (h : Readable e z) (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => (z t).entry (.inl (w t))) := by
  have x := start_time (w := w) h hw
  have y := stop_time (w := w) h hw
  have price := ((toll_time (w := w) h hw).add y.snd).add x.snd
  have cap := ceiling_time (a := fun t => (w t).1) h hw.fst
  exact (h.wire (w := w) hw).pair ((x.fst.pair
    (y.fst.pair ((Runs.const 0).pair (cap.pair price)))).congr fun t => (z t).wire_row (w t))

theorem gate_entry (h : Readable e z) (hk : Runs e (fun t => key (k t))) :
    Runs e (fun t => (z t).entry (.inr (k t))) := by
  have a := (h.site (i := fun t => (k t).1) hk.fst).snd.fst
  have c := GateTape.lookup (i := fun t => (k t).2) (a := fun _ => gid)
    (f := fun t => ((z t).a (k t).1).central) (fun _ => gid_inj) a.snd.snd.fst hk.snd
  have test : Runs e (fun t => decide ((k t).2 = core (Fin (z t).n))) := by
    apply (hk.snd.equal (.const (none,none))).congr
    intro t
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change gid (k t).2 = gid (core (Fin (z t).n)) ↔ _
    exact gid_inj.eq_iff
  have i := gate_number (k := k) h hk false
  have j := gate_number (k := k) h hk true
  exact (h.inner (k := k) hk).pair ((i.pair (j.pair
    ((test.branch (.const 1) (.const 0)).pair
      ((test.branch (.const 0) (.const 1)).pair c)))).congr fun t => (z t).gate_row (k t))

end ATSP.Runtime.EulerCircuit
