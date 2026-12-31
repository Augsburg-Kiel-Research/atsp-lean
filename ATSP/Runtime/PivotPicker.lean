/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PivotGeneration
public import ATSP.Runtime.EulerDecision
public import ATSP.Runtime.DecisionGenerator

/-! # The uniform binary machine for the adaptive choice of deletion walks -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Decision
open ATSP.Machine Pricing Reach EulerPaths Rank Prices.Compact BoxLP

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x : ∀ t, Amount (Fin (n t))} {p : ∀ t, Point (Fin (n t))}
    {L : ∀ t, List (Fin (n t))} {T B S : ∀ t, Finset (Fin (n t))}
    {r : ∀ t, Fin (n t)}

theorem shores_time (ho : HasOrder e L) (hp : HasHeights e p) (hb : HasVertices e B)
    (hs : HasVertices e S) (ht : HasVertices e T) :
    HasShores e (fun t => shores (L t) (p t) (B t) (S t) (T t)) := by
  let l := fun t => Paths.remaining (L t) (p t) (B t) (S t)
  let k := fun t U => ATSP.Machine.pack (vertex (n t)) U
  have i : HasVertices (read l e k) (fun u => u.item) := Runs.item _ _ _
  have j : HasVertices (read l e k) (fun u => T u.w) := ht.capture
  exact (remaining_time ho hp hb hs).filter (fun t U => decide (U ⊆ T t)) (i.subset j)

private theorem plug (g : ∀ t, Pivot.Generator (Fin (n t)))
    (L : ∀ t, List (Fin (n t))) (x : ∀ t, Amount (Fin (n t))) (p : ∀ t, Point (Fin (n t)))
    (B S T : ∀ t, Finset (Fin (n t))) (q : ∀ t, Amount (Fin (n t)))
    (h : Scan e (fun t =>
      let M := shores (L t) (p t) (B t) (S t) (T t)
      let D := Paths.level (L t) (x t) (T t) (Sparse.edge (p t) (B t))
      let a := Pivot.Rates.mk (p t) (B t) (S t) D
      g t (L t) M (x t) (T t) (vertices (T t) (L t)) M.toFinset
        (fun U : M.toFinset => a.fee U.val)
        (normalized (L t) (x t) (T t) (Sparse.edge (p t) (B t)) D))
      (fun _ => Process.Journal.describe)) :
    Scan e (fun t => source (g t) (L t) (x t) (p t) (B t)
      (S t) (T t) (q t)) (fun _ => Process.Journal.describe) := h

theorem walk_list_time (hr : Runs e (fun t => (r t).val))
    (ho : HasOrder e L) (hx : HasGraph e x) (hp : HasHeights e p)
    (hb : HasVertices e B) (hs : HasVertices e S) (ht : HasVertices e T)
    (q : ∀ t, Amount (Fin (n t))) :
    Scan e (fun t => source (Pivot.generate (solver standard)) (L t) (x t) (p t) (B t)
      (S t) (T t) (q t)) (fun _ => Process.Journal.describe) := by
  let c := fun t => Paths.level (L t) (x t) (T t) (Sparse.edge (p t) (B t))
  let a := fun t => Pivot.Rates.mk (p t) (B t) (S t) (c t)
  have hc : Runs e c := level_time (s := r) (p := p) (B := B) ho hx ht (hp.list hb) hr
  have ha : Pivot.HasRates e a := hp.pair (hb.pair (hs.pair hc))
  have h := shores_time ho hp hb hs ht
  refine plug (fun _ => Pivot.generate (solver standard)) L x p B S T q ?_
  exact Pivot.generate_time ho hx ht h (vertices_time ht ho) ha
    (h.toSet (a := fun t => ATSP.Machine.pack (vertex (n t))))
    (normalized_time (y := p) (B := B) ho hx ht (hp.list hb) hc)

theorem source_time (hr : Runs e (fun t => (r t).val))
    (ho : HasOrder e L) (hx : HasGraph e x) (hp : HasHeights e p) (hb : HasVertices e B) :
    SourceTime e (fun t => source (Pivot.generate (solver standard)) (L t) (x t) (p t)
      (B t)) := by
  intro Γ D inst z f U V q hz hu hv _
  exact walk_list_time (e := z) (r := fun t => r (f t)) (L := fun t => L (f t))
    (x := fun t => x (f t)) (p := fun t => p (f t)) (B := fun t => B (f t))
    (hr.base hz) (ho.base hz) (hx.base hz) (hp.base hz) (hb.base hz) hu hv q

private theorem specialize_picker (g : ∀ t, Pivot.Generator (Fin (n t)))
    (full : ∀ t i, i ∈ L t) (hr : Runs e (fun t => (r t).val))
    (ho : HasOrder e L) (hx : HasGraph e x) (hp : HasHeights e p) (hb : HasVertices e B)
    (hf : SourceTime e (fun t => source (g t) (L t) (x t) (p t) (B t)))
    (hg : SourceTime e (fun t => source (g t) (L t) (rev (x t)) (p t) (B t))) :
    Process.Journal.PickerTime e (fun t => special (g t)
      (r t) (L t) (full t) (x t) (p t) (B t)) := by
  unfold special
  exact picker_time (F := fun t => source (g t) (L t) (x t) (p t) (B t))
    (G := fun t => source (g t) (L t) (rev (x t)) (p t) (B t)) (r := r) full hr ho hx hp hb hf hg

theorem special_time (full : ∀ t i, i ∈ L t) (hr : Runs e (fun t => (r t).val))
    (ho : HasOrder e L) (hx : HasGraph e x) (hp : HasHeights e p) (hb : HasVertices e B) :
    Process.Journal.PickerTime e (fun t => special (Pivot.generate (solver standard))
      (r t) (L t) (full t) (x t) (p t) (B t)) := by
  exact specialize_picker (r := r) (fun _ => Pivot.generate (solver standard)) full hr ho hx hp hb
    (source_time (r := r) hr ho hx hp hb)
    (source_time (r := r) hr ho (transpose_time hx) hp hb)

end ATSP.Runtime.Decision
