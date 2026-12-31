/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Retain
public import ATSP.Runtime.OptimizeBatch

/-! # The retained data determine the adjusted affine prices

The ordinary charge sums over the compact price table. A special
charge uses the original model and its marginal evaluations at the
two selected vertices. The exact signed trial is unchanged.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Retain
open Finset ATSP.Path ATSP.Local Prices Deletion Rank ATSP.Certificate.Tour
open ATSP.Prices.Compact (Point prices)

variable {V : Type} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ : Amount V} {p : Point V} {Y : Shore B → ℚ} {n : ℕ}

def specialLines (p : Point V) (d : Local.Decision x φ (prices p B) S T) : Lines :=
  let M := d.m.model
  let i := M.value d.x₀ d.y₀ d.H.start
  let j := M.value d.x₀ d.y₀ d.H.stop
  let z := Decision.point M d.x₀ d.y₀
  let A := Decision.relevant (Reach.active p B) S T
  let w := fare (A := A) (fun R => rawPrice (prices p B) S R.val / d.L) d.H.start d.H.trail
  quoted d.L w (incoming φ T) (outgoing φ T) i.a j.b (Table.armAt i j d.r) (i.k+j.g)
    (Table.xAt z i j d.k) (Table.yAt i j d.k) (Table.zAt i j d.k)

theorem specialLines_eq (d : Local.Decision x φ (prices p B) S T) :
    specialLines p d = d.lines := by
  unfold specialLines GenericDecision.lines
  dsimp only
  rw [Decision.relevant_eq (Reach.active_spec p B).2,Decision.charge_eq]
  rfl

variable {f : Fin n → Node x (prices p B)} (F : Control f S) (i : Fin n)

/-- A formula for each orientation of the retained node at each scale. -/
def lines (e : Entry (f i) (F.lower i) (Clear F i)) : Lines :=
  match e with
  | .regular D .. => fun Q o =>
      usual (Network.charge (Sparse.edge p B) (f i).i (f i).l) D
        (input F i o) (exit F i o) Q (enabled F i Q o)
  | .forward _ d .. => specialLines p d
  | .backward _ d .. => Local.flip (specialLines p d)

theorem priced (e : Entry (f i) (F.lower i) (Clear F i)) : Priced F i (lines F i e) := by
  cases e with
  | regular D hd ho =>
    simp only [lines,Sparse.edge_eq]
    exact .regular D hd ho
  | forward hc d hi hj hl =>
    simp only [lines,specialLines_eq]
    exact .forward hc d hi hj hl
  | backward hc d hi hj hl =>
    simp only [lines,specialLines_eq]
    exact .backward hc d hi hj hl

section
variable {g : Fin n → Node x Y} {G : Control g S} {j : Fin n}
    {solver : Optimize.Solver} (hs : Optimize.Correct solver)
    (e : Entry (g j) (G.lower j) (Clear G j))

variable [BoxLP.Order V]

def adjusted (hs : Optimize.Correct solver) (G : Control g S) (j : Fin n)
    (e : Entry (g j) (G.lower j) (Clear G j)) :
    let H := Optimize.adjusted solver hs G
    Entry (g j) (H.lower j) (Clear H j) :=
  let spec := Optimize.adjusted_spec hs G
  e.replace (spec.2.2.1 j) (spec.2.2.2 j)

theorem adjusted_tag : (adjusted hs G j e).tag = e.tag :=
  e.replace_tag ((Optimize.adjusted_spec hs G).2.2.1 j) ((Optimize.adjusted_spec hs G).2.2.2 j)

end

end ATSP.Runtime.Retain
