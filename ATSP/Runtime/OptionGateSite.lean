/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGateFlags
public import ATSP.Runtime.OptionGateStopped
public import ATSP.Runtime.GateFactory

/-! # Subdivided graphs. The two branches of the cached gate factory -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 420000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open GateTape (items Catalog product table read_table lookup both)
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices)
open ATSP.Machine Local OfferLP BoxLP Gate Deletion Scaled

variable {m k : ℕ} {S T : Finset (V m)} {a : Amount (V m)} {Y : Prices.Shore S → ℚ}
    {f : Fin k → Node a Y} {F : Control f T} {P : Finset ℚ} {i j : Fin k}
    {d : Fin k → Data (V m)} {σ τ : ℚ} {r : Fin k → Line}
    {c : DirectedMetric (V m)} {π : V m → ℚ}

attribute [local irreducible] Gate.active ActivePlan.stopped

def pending (o : Oracle (V m)) (hz : ∀ i, Valid (f i) (d i))
    (v : ValidPattern F P σ τ) (sys : Prices.System 0 (Prices.arcCost c) a Y π)
    (hr : ∀ i, Oriented F i (r i)) (i : Fin k) (ha : Awake F (low F P) i) :=
  ((Gate.tabulate (fun i => Gate.prepare o (hz i) v sys (hr i))).read i).get ha

theorem pending_eq (o : Oracle (V m)) (hz : ∀ i, Valid (f i) (d i))
    (v : ValidPattern F P σ τ) (sys : Prices.System 0 (Prices.arcCost c) a Y π)
    (hr : ∀ i, Oriented F i (r i)) (ha : Awake F (low F P) i) :
    pending o hz v sys hr i ha = Gate.active o (hz i) v ((hr i).live v sys ha) := by
  rw [pending,Gate.read_eq,Gate.prepare,dite_eq_left (enabled_eq.mpr ha)]
  rfl

def pick (o : Oracle (V m)) (hz : ∀ i, Valid (f i) (d i))
    (v : ValidPattern F P σ τ) (sys : Prices.System 0 (Prices.arcCost c) a Y π)
    (hr : ∀ i, Oriented F i (r i)) (j : Fin k) :=
  (Gate.chooseSite o (hz j) v (hr j) (pending o hz v sys hr)).val

theorem pick_awake (o : Oracle (V m)) (hz : ∀ i, Valid (f i) (d i))
    (v : ValidPattern F P σ τ) (sys : Prices.System 0 (Prices.arcCost c) a Y π)
    (hr : ∀ i, Oriented F i (r i)) (ha : Awake F (low F P) j) :
    pick o hz v sys hr j = (Gate.active o (hz j) v ((hr j).live v sys ha)).site := by
  rw [← pending_eq o hz v sys hr ha]
  exact (Gate.chooseSite o (hz j) v (hr j) (pending o hz v sys hr)).property.1 ha

theorem pick_stopped (o : Oracle (V m)) (hz : ∀ i, Valid (f i) (d i))
    (v : ValidPattern F P σ τ) (sys : Prices.System 0 (Prices.arcCost c) a Y π)
    (hr : ∀ i, Oriented F i (r i)) (h : Shut F P i j) :
    pick o hz v sys hr j =
      ((Gate.active o (hz i) v ((hr i).live v sys h.1)).stopped o (hz j) v h (hr j)).val := by
  let : DecidablePred (fun i => Shut F P i j) := by
    intro i
    unfold Shut Awake Local.low
    infer_instance
  let t := Gate.first (fun i => Shut F P i j) (List.finRange k) ⟨i,List.mem_finRange i,h⟩
  have ht := t.property.2
  have off : ¬enabled F j P false = true := mt enabled_eq.mp h.sleep
  have hs : pick o hz v sys hr j =
      ((pending o hz v sys hr t.val ht.1).stopped o (hz j) v ht (hr j)).val := by
    rw [pick,Gate.chooseSite,dite_eq_right off]
  rw [hs,pending_eq]
  have aux (i' : Fin k) (h' : Shut F P i' j) :
      ((Gate.active o (hz i') v ((hr i').live v sys h'.1)).stopped o (hz j) v h' (hr j)).val =
      ((Gate.active o (hz i) v ((hr i).live v sys h.1)).stopped o (hz j) v h (hr j)).val := by
    obtain rfl := h'.unique h
    rfl
  exact aux _ ht

end ATSP.Runtime.OptionGate
