/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimePlans
public import ATSP.Runtime.ReturnBudget

/-! # The common scale coefficient from prices and component diameters -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 145000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Prices Prices.Compact

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t v : ∀u, Fin (n u)} {x : ∀u, Amount (Fin (n u))}
    {p : ∀u, Point (Fin (n u))} {D : ∀u, Finset (Fin (n u))}
    {c : ∀u, DirectedMetric (Fin (n u))}
    (H : ∀u, System (terminals (s u) (t u)) (arcCost (c u)) (x u)
      (prices (p u) {s u,t u}) (p u).π)

theorem Core.diameter_time (z : Core e x p s t) (hv : Runs e (fun u => (v u).val)) :
    Runs e (fun u => Return.diameter (routing H u) (finOrder (n u)).full (v u)) := by
  let k := fun u => Return.extreme (routing H u) (finOrder (n u)).full (v u)
  have h := extreme_time H z.graph z.heights z.start z.stop hv
  have g := z.route H (v := v) (i := fun u => (k u).1) (j := fun u => (k u).2) hv h.fst h.snd
  exact covered_time (p := p) (B := fun u => {s u,t u}) (v := fun u => (k u).1.val)
    (l := fun u => ((routing H u).route (v u) (k u)).path) z.book g.fst g.snd.snd

theorem Core.coefficient_time (z : Core e x p s t) (hd : HasVertices e D)
    (feas : ∀u, PathFeasible (s u) (t u) (x u)) :
    Runs e (fun u => Return.coefficient (finOrder (n u)).full (routing H u) (D u)) := by
  let M := setRead D e (fun u => vertex (n u))
  have g := z.base (g := M) Cursor.w (Runs.input _).fst
  have hi : Runs M (fun u => u.item.val) := HasSet.item
  have hh := g.diameter_time (fun u => H u.w) (v := fun u => u.item) hi
  have hs := hd.sum (fun u => Return.diameter (routing H u) (finOrder (n u)).full)
    hh
  have ht := (z.book.select (fun _ i => i.2) (Runs.slot (e := e)
    (u := fun u => ledger (p u) {s u,t u})).snd).sum
  apply (ht.add hs).congr
  intro u
  rw [Return.coefficient,Sparse.edge_eq,toll_value (feas u) (H u)]
  exact congrArg (· + _) ((total_eq (p u) {s u,t u} (fun _ r => r)).trans
    (Sparse.sum _ _ (fun _ r => r) (fun _ => rfl)))

end ATSP.Runtime.ReturnTime
