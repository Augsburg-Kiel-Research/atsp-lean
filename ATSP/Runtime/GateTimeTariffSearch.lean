/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeTariffEval

/-! # Evaluating the first feasible trial and returning its two charges -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 240000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Decision
open ATSP.Machine Pricing Reach Prices.Compact ATSP.Certificate.Tour Process.Journal
open scoped Classical

variable {Ω : Type} {R : Type} [ATSP.Machine.Code R] {e : Ω → R} {n : Ω → ℕ}
    {x φ : ∀ t, Amount (Fin (n t))} {B S T : ∀ t, Finset (Fin (n t))}
    {p : ∀ t, Point (Fin (n t))} {Q : Ω → Finset ℚ}
    {vs : ∀ t, List (T t)} {C : ∀ t, List (Local.Candidate (x t) (T t))}
    {w : ∀ t, Trial (x t) (T t)}

variable {s : Scales.Row} {d y : Ω → ℚ}
    {L W : ∀ t, Table.Labels (Fin (n t) × Fin (n t)) (T t) s}
    {G : ∀ t, Table.Geometry (T t)}

theorem tariff_search_time (hs : Table.Bounds s)
    (hL : HasLabels e (fun t => arcKey (n t)) (fun t => regionKey (T t)) L)
    (hW : HasLabels e (fun t => arcKey (n t)) (fun t => regionKey (T t)) W)
    (hG : HasGeometry e (fun t => regionKey (T t)) G) (hy : Runs e y)
    (hp : HasHeights e p) (hb : HasVertices e B) (hS : HasVertices e S)
    (ht : HasVertices e T) (hd : Runs e d) (hc : Scan e C (fun _ => candidateCode))
    (hv : Scan e vs (fun t => regionKey (T t)))
    (hφ : HasGraph e φ) (hq : HasSet e (fun _ => number) Q) (o : Bool) :
    Runs e (fun t => ((trials (C t) (vs t)).find?
      (accepts hs (L t) (W t) (G t) (p t) (B t) (S t) (d t) (y t))).map
        (tariff hs (L t) (W t) (G t) (p t) (B t) (S t) (d t) (φ t) (Q t) o)) := by
  let ys := fun t => trials (C t) (vs t)
  let z := read ys e (fun _ => trialCode)
  have he : Runs z (fun t => e t.w) := (Runs.input _).fst
  have h := accepts_time (e := z) (L := fun t => L t.w) (W := fun t => W t.w)
    (G := fun t => G t.w) (p := fun t => p t.w) (B := fun t => B t.w)
    (S := fun t => S t.w) (T := fun t => T t.w) (w := fun t => t.item)
    (d := fun t => d t.w) (y := fun t => y t.w) hs
    (hL.base he) (hW.base he) (hG.base he) hy.capture hp.capture hb.capture hS.capture
    ht.capture hd.capture (Runs.item _ _ _)
  have a := (trials_time hc hv).filter (fun t =>
    accepts hs (L t) (W t) (G t) (p t) (B t) (S t) (d t) (y t)) h
  let good := fun t => (ys t).filter (accepts hs (L t) (W t) (G t) (p t) (B t) (S t) (d t) (y t))
  let z' := read good e (fun _ => trialCode)
  have he' : Runs z' (fun t => e t.w) := (Runs.input _).fst
  have heads := a.map (fun t => tariff hs (L t) (W t) (G t) (p t) (B t) (S t) (d t) (φ t) (Q t) o)
    (tariff_time (e := z') (L := fun t => L t.w) (W := fun t => W t.w) (G := fun t => G t.w)
      (w := fun t => t.item) (x := fun t => x t.w) (φ := fun t => φ t.w) (Q := fun t => Q t.w) (p := fun t => p t.w)
      (B := fun t => B t.w) (S := fun t => S t.w) (T := fun t => T t.w)
      (d := fun t => d t.w) hs (hL.base he') (hW.base he')
      (hG.base he') hφ.capture hp.capture hb.capture hS.capture ht.capture
      hd.capture hq.capture o (Runs.item _ _ _))
  apply (Runs.atIndex heads (.const 0)).congr
  intro t
  dsimp only
  rw [← List.head?_eq_getElem?,List.head?_map,List.head?_filter]

end ATSP.Runtime.Decision
