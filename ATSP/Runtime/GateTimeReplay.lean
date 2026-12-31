/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeTariffEq
public import ATSP.Runtime.GateTimeOrigin

/-! # Replaying the retained affine tariff from a deletion record

The original split determines the signed trial. The adjusted masses
and activation flags are used only by the ordinary branch.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Retain
open Finset ATSP.Path ATSP.Local Prices Deletion Rank ATSP.Certificate.Tour
open ATSP.Prices.Compact (Point prices)
open ATSP.Runtime.Decision (Source Request rawRates)

variable {m : ℕ} {B S T : Finset (Fin m)} {x φ : Amount (Fin m)}
    {p : Point (Fin m)} {L K : List (Fin m)} {c : DirectedMetric (Fin m)} {π : Fin m → ℚ}
    {F R : Source (Fin m)} {g : Node x (prices p B)} {a : Prop}

def atEntry (e : Entry g φ a) (Q : Finset ℚ) (o : Bool) (d y : ℚ) (active : Bool) :=
  match e with
  | .regular D .. => usual (Network.charge (Sparse.edge p B) g.i g.l) D d y Q active
  | .forward _ u .. => specialLines p u Q o
  | .backward _ u .. => specialLines p u Q (!o)

def replay (r : Fin m) (L K : List (Fin m)) (full : ∀ i, i ∈ K) (x φ : Amount (Fin m))
    (p : Point (Fin m)) (B S T : Finset (Fin m)) (F R : Source (Fin m)) (b : Bool)
    (i : Fin m) (l : List (Fin m)) (Q : Finset ℚ) (o : Bool) (d y : ℚ) (active : Bool) :=
  if Process.call L x φ T (Sparse.edge p B) b then
    if Paths.needs K x φ T (Sparse.edge p B) then
      (rawRates r K full x φ p B S T F Q o).getD (0,0)
    else (rawRates r K full (rev x) (rev (x-φ)) p B S T R Q (!o)).getD (0,0)
  else usual (Network.charge (Sparse.edge p B) i l)
    (Paths.level L x T (Sparse.edge p B)) d y Q active

def faithful (r : Fin m) (L K : List (Fin m)) (full : ∀ i, i ∈ K)
    (x : Amount (Fin m)) (p : Point (Fin m)) (B : Finset (Fin m)) (F R : Source (Fin m)) :
    Invariant x (prices p B) :=
  fun {g φ a} e => ∀ b, (a ↔ b = true) → ∀ Q o d y active,
    replay r L K full x φ p B g.prior g.zone F R b g.i g.l Q o d y active =
      atEntry e Q o d y active

def onStep (H : Invariant x (prices p B)) {ht : Block x (prices p B) S T} {b : Bool}
    {w : Process.Walk (Fin m) × Option (Stamp (Fin m))} (z : Step ht φ b w) :=
  H z.entry

attribute [local irreducible] winner Decision.source

theorem rule_faithful (r : Fin m) (base : ∀ i, i ∈ L) (full : ∀ i, i ∈ K) (nd : K.Nodup)
    (h : System 0 (arcCost c) x (prices p B) π) (hx : TourFeasible x)
    (hf : Decision.Covers K x p B F) (hr : Decision.Covers K (rev x) p B R) :
    Preserved (faithful r L K full x p B F R) (rule r base full nd h hx hf hr) := by
  intro S T ht proper W φ sp sub b
  change onStep (faithful r L K full x p B F R) (rule r base full nd h hx hf hr S T ht proper W φ sp sub b)
  unfold rule
  dsimp only
  split
  · next hc =>
    have cmp := Paths.compact_test full h.nonneg ht φ
    split
    · next hn =>
      intro b' hb' Q o d y active
      obtain rfl : b = b' := Bool.eq_iff_iff.mpr hb'
      let q : Request x φ p B S T :=
        ⟨K,full,nd,c,π,h,hx,ht,proper,sp.nonneg,sp.le,sp.input_le_exit sub⟩
      have hh := q.winner_rates r hf (cmp.mp hn) Q o
      rw [replay,ite_eq_left hc,ite_eq_left hn]
      exact congrArg (fun z => z.getD (0,0)) hh
    · next hn =>
      have sr := sp.reversed hx
      intro b' hb' Q o d y active
      obtain rfl : b = b' := Bool.eq_iff_iff.mpr hb'
      let q : Request (rev x) (rev (x-φ)) p B S T :=
        ⟨K,full,nd,_,_,reverse_system h hx,rev_feasible hx,reverse_block ht,proper,
          sr.nonneg,sr.le,sr.input_le_exit sub⟩
      have need := ((Process.call_spec base h ht φ b).mp hc).2
      have hh := q.winner_rates r hr (need.resolve_left (mt cmp.mpr hn)) Q (!o)
      rw [replay,ite_eq_left hc,ite_eq_right hn]
      exact congrArg (fun z => z.getD (0,0)) hh
  · next hc =>
    intro b' hb' Q o d y active
    obtain rfl : b = b' := Bool.eq_iff_iff.mpr hb'
    rw [replay,ite_eq_right hc]
    rfl

end ATSP.Runtime.Retain
