/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerSeedRoutes
public import ATSP.Runtime.SeedSearch
public import ATSP.Runtime.EulerCertify

/-! # Evaluating seed savings using the compact point and the directed costs -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
@[expose] public section
namespace ATSP.Runtime.SeedSearch
open ATSP.Machine Pricing Reach Prices.Compact SeedRoutes Cover.Marks Network ATSP.Path

private theorem collected_eq {n : ℕ} (p : Point (Fin n)) (B S : Finset (Fin n)) :
    (∑ i ∈ Sparse.valid p B, met i (rate p i) S) = Sparse.collected p B S := by
  rw [Sparse.collected,Sparse.shores,Finset.sum_image]
  · exact (Finset.sum_attach (Sparse.valid p B) (fun i => met i (rate p i) S)).symm
  · intro a _ b _ he
    exact Subtype.ext (congrArg (fun S : Prices.Shore B => S.val) he)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {B S : ∀ t, Finset (Fin (n t))} {p : ∀ t, Point (Fin (n t))}
    {c : ∀ t, DirectedMetric (Fin (n t))} {w : ∀ t, Walk (Fin (n t))}

theorem collected_time (hp : HasHeights e p) (hb : HasVertices e B) (hs : HasVertices e S) :
    Runs e (fun t => Sparse.collected (p t) (B t) (S t)) := by
  let z := setRead (fun t => Sparse.valid (p t) (B t)) e (fun t => pack (vertex (n t)))
  have i : HasVertices z (fun t => t.item) := HasSet.item
  have a : HasVertices z (fun t => S t.w) := hs.capture
  have r := HasHeights.value (e := z) (p := fun u => p u.w) hp.capture i
  exact ((hp.valid hb).sum (fun t j => met j (rate (p t) j) (S t))
    ((disjoint_time i a).branch (.const 0) r)).congr (fun _ => collected_eq _ _ _)

theorem cost_time (hn : Runs e n) (hc : Runs e (fun t => MetricTape.entries (c t)))
    (hw : Runs e (fun t => routeCode (w t))) :
    Runs e (fun t => charge (c t).cost (w t).1 (w t).2) := by
  apply (EulerPaths.charge_time (EulerPaths.primal_time hn hc) hw.fst hw.snd).congr
  intro t
  refine EulerPaths.fee_map (f := vertex (n t)) (fun i j => ?_) (w t).1 (w t).2
  exact (EulerPaths.grid_value _ i j).trans (by rw [Pricing.val,MetricTape.read]; rfl)

theorem saving_time (hp : HasHeights e p) (hb : HasVertices e B)
    (hc : Runs e (fun t => MetricTape.entries (c t)))
    (hw : Runs e (fun t => routeCode (w t))) :
    Runs e (fun t => decide (saving (Fintype.card (Fin (n t)))
      (Sparse.collected (p t) (B t) Finset.univ) ≤ 3585 / 1000 *
        Sparse.collected (p t) (B t) ((w t).1 :: (w t).2).toFinset -
          charge (c t).cost (w t).1 (w t).2)) := by
  have vs : HasOrder e (fun t => (w t).1 :: (w t).2) := hw.fst.cons hw.snd
  have left := ((Runs.const (7755 / 1000 : ℚ)).div hp.fst.cast).mul
    (collected_time hp hb (Pricing.vertices hp.fst))
  have right := (Runs.const (3585 / 1000 : ℚ)).mul
    (collected_time hp hb (vs.toSet (a := fun t => vertex (n t))))
  apply (left.le (right.sub (cost_time (w := w) hp.fst hc hw))).congr
  intro t
  simp only [saving,Fintype.card_fin]

end ATSP.Runtime.SeedSearch
