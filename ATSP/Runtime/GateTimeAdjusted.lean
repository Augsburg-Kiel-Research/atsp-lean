/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeGenerated

/-! # Replaying the affine lines after the split adjustment -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Retain
open Finset ATSP.Path ATSP.Local Prices Deletion Rank ATSP.Certificate.Tour
open ATSP.Prices.Compact (Point prices)

variable {m : ℕ} {S : Finset (Fin m)} {r : Fin m}
    {L : List (Fin m)} {c : DirectedMetric (Fin m)} {E : BoxLP.Enumeration}
    {gen : Pivot.Generator (Fin m)} {full : ∀ i, i ∈ L}
variable {B T : Finset (Fin m)} {x φ ψ : Amount (Fin m)} {p : Point (Fin m)}
    {k : ℕ} {f : Fin k → Node x (prices p B)} {a : Prop}

theorem special_replace (d : Local.Decision x φ (prices p B) S T) (h : Boundary T φ ψ) :
    specialLines p (d.replace h) = specialLines p d := by
  unfold specialLines
  dsimp only [Local.Decision.replace,Local.GenericDecision.replace,Local.GenericData.replace]
  rw [h.enter,h.exit]

theorem atEntry_eq (G : Control f S) (i : Fin k) (v : Entry (f i) φ a)
    (eq : a ↔ Clear G i) (h : a → Boundary (f i).zone φ (G.lower i)) (Q : Finset ℚ) (o : Bool) :
    atEntry v Q o (Local.input G i o) (Local.exit G i o) (Local.enabled G i Q o) =
      lines G i (v.replace eq h) Q o := by
  cases v with
  | regular => rfl
  | forward => simp only [atEntry,Entry.replace,lines,special_replace]
  | backward hc d =>
    exact congrArg (fun z : Lines => z Q (!o)) (special_replace d ((h hc).opposed x)).symm

attribute [local irreducible] Decision.source Pivot.generate rule Optimize.adjusted

theorem Plan.replay_eq (t : Plan gen E r L full c S) (ht : t.Good) (i : Fin t.n)
    (b : Bool) (hb : Clear t.F i ↔ b = true) (Q : Finset ℚ) (o : Bool) :
    replay r L L.dedup (fun i => List.mem_dedup.mpr (full i)) t.a.1 (t.F.lower i)
      t.a.2 {r} (t.f i).prior (t.f i).zone
      (Decision.source gen L.dedup t.a.1 t.a.2 {r})
      (Decision.source gen L.dedup (rev t.a.1) t.a.2 {r}) b (t.f i).i (t.f i).l Q o
      (Local.input t.G i o) (Local.exit t.G i o) (Local.enabled t.G i Q o) =
      t.fees i Q o := by
  have hh := Optimize.adjusted_spec (BoxLP.correct E) t.F
  exact (ht i b hb Q o _ _ _).trans
    (atEntry_eq t.G i (t.saved i).entry (hh.2.2.1 i) (hh.2.2.2 i) Q o)

end ATSP.Runtime.Retain
