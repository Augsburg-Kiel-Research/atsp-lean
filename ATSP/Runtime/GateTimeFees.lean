/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeReplayTime

/-! # Computing the full list of tariffs from both sets of records -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.GateTape
open ATSP.Machine Pricing Reach Local Gate Deletion Scaled Prices.Compact Rank

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {S : ∀ u, Finset (Fin (n u))} {r : ∀ u, Fin (n u)}
    {L : ∀ u, List (Fin (n u))} {full : ∀ u i, i ∈ L u}
    {c : ∀ u, DirectedMetric (Fin (n u))}
    {t : ∀ u, Retain.Plan (Pivot.generate (BoxLP.solver BoxLP.standard))
      BoxLP.standard (r u) (L u) (full u) (c u) (S u)}
    {q : Ω → Scale.Test}
    {I : ∀ u, Fin (t u).n} {Q : Ω → Finset ℚ}

attribute [local irreducible] Decision.source Pivot.generate Retain.Plan.fees Optimize.adjusted

theorem node_fee_time (ht : ∀ u, (t u).Good)
    (hx : HasGraph e (fun u => (t u).a.1)) (hp : HasHeights e (fun u => (t u).a.2))
    (hr : Runs e (fun u => (r u).val)) (ho : Reach.HasOrder e L)
    (hf : HasRecords e (fun u => (t u).F)) (hg : HasRecords e (fun u => (t u).G))
    (hi : Runs e (fun u => (I u).val)) (hq : HasSet e (fun _ => number) Q) (o : Bool) :
    Runs e (fun u => (t u).fees (I u) (Q u) o) := by
  let V := fun u => (t u).f (I u)
  let K := fun u => (L u).dedup
  have hk : Reach.HasOrder e K :=
    (Runs.dedup ho).congr fun u => List.dedup_map_of_injective (vertex (n u)).injective _
  have hb := anchor_time hr
  have recd := record_time hf hi
  have hs : HasVertices e (fun u => (V u).prior) := recd.fst
  have hz : HasVertices e (fun u => (V u).zone) := recd.snd.fst
  have hφ : HasGraph e (fun u => (t u).F.lower (I u)) := hx.fst.pair recd.snd.snd.snd.fst
  have hforward := Decision.walk_list_time (r := r) hr hk hx hp hb hs hz
    (fun u => (t u).F.lower (I u))
  have hbackward := Decision.walk_list_time (r := r) hr hk (EulerPaths.transpose_time hx)
    hp hb hs hz (fun u => rev ((t u).a.1 - (t u).F.lower (I u)))
  have he := masses_time o hx hg hi
  let gen := fun u => Pivot.generate (V := Fin (n u)) (BoxLP.solver BoxLP.standard)
  have h := Retain.replay_time (K := K) (r := r) (L := L)
    (i := fun u => (V u).i) (l := fun u => (V u).l)
    (F := fun u => Decision.source (gen u) (K u) (t u).a.1 (t u).a.2 {r u})
    (G := fun u => Decision.source (gen u) (K u) (rev (t u).a.1) (t u).a.2 {r u})
    (fun u i => List.mem_dedup.mpr (full u i)) hr ho hk hx hφ hp hb hs hz
    hforward hbackward (clear_time hx hf hi)
    recd.snd.snd.snd.snd.fst recd.snd.snd.snd.snd.snd.snd
    hq o he.1 he.2 (activation_time o hx hg hq hi)
  exact h.congr fun u => (t u).replay_eq (ht u) (I u) _ (clearFlag_iff _ _) (Q u) o

theorem fees_time (ht : ∀ u, (t u).Good)
    (hx : HasGraph e (fun u => (t u).a.1)) (hp : HasHeights e (fun u => (t u).a.2))
    (hr : Runs e (fun u => (r u).val)) (ho : Reach.HasOrder e L)
    (hf : HasRecords e (fun u => (t u).F)) (hg : HasRecords e (fun u => (t u).G)) :
    FeesTime e (fun u => (t u).fees) := by
  intro Γ A inst z f P o hz hq
  let V := fun u => List.finRange (t (f u)).n
  have hi := Runs.item V z (fun _ => Fin.val)
  let g : Cursor V → Ω := fun v => f v.w
  have h : Runs (read V z (fun _ => Fin.val)) (fun v => e (g v)) := hz.capture
  refine Scan.map (verts (n := fun u => (t (f u)).n) ((count_time hg).base hz)) _ ?_
  exact node_fee_time (t := fun v => t (g v)) (I := fun v => v.item)
    (Q := fun v => P v.w) (fun v => ht (g v)) (hx.base h) (hp.base h) (hr.base h)
    (ho.base h) (hf.base h) (hg.base h) hi hq.capture o

end ATSP.Runtime.GateTape
