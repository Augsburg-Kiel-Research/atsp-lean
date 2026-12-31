/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRegional
public import ATSP.Runtime.OptionGateSchedule
public import ATSP.Runtime.ReturnTimeWinner

/-! # From the winning scale and orientation to the returned path

Ordering the two distributions at a gate changes just their pairing.
The recorded flows, plans and prices can be reused by the regional routine.
The bound on the original flow comes from the initial capped optimization.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Return Deletion
open Prices.Compact (Point)
variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {s t : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))}
    {p : ∀ u, Point (Fin (n u))} {D : ∀ u, Finset (Fin (n u))}
    {c : ∀ u, DirectedMetric (Fin (n u))} {feas : ∀ u, PathFeasible (s u) (t u) (x u)}
    {P : ∀ u, ReturnPlan (feas u) (D u)} {μ b : ℚ} {σ τ : Ω → ℚ} {o : Bool}
    {Y : ∀ u, Region (Fin (n u)) → ℚ}
    {w : ∀ u, Fin (l u) → Node (directed o (feas u)) (Y u)}
    {F : ∀ u, Control (w u) (seed (P u))} {pattern : Ω → Finset ℚ}
    {r : ∀ u, Fin (l u) → Local.Line} {a : ∀ u, Ordered.Package (F u) (pattern u) (σ u) (τ u) (r u)}

theorem viaPackage_time (z : Core e x p s t) (hd : HasVertices e D) (hp : Ready e P)
    (rep : ∀ u, Representatives (x u) (D u))
    (H : ∀ u, System (terminals (s u) (t u)) (arcCost (c u)) (x u)
      (Compact.prices (p u) {s u,t u}) (p u).π)
    (hy : ∀ u, Y u = Rooted.prices (x u) (D u) (Compact.prices (p u) {s u,t u}))
    (bound : ∀ u a, x u a ≤ (Capacity.cap (Fintype.card (Fin (n u))) : ℚ))
    (hu : ∀ u, σ u ≤ 3) (hl : ∀ u, 2 ≤ σ u)
    (hb : ∀ u, σ u * coefficient (finOrder (n u)).full (routing H u) (D u) +
      (∑ i, Local.evalAt (r u i) (pattern u) (σ u)) ≤
      μ * coefficient (finOrder (n u)).full (routing H u) (D u) +
        b * unpaidTotal (P u) (Compact.prices (p u) {s u,t u}))
    (hs : Runs e σ) (hf : OptionTape.HasRecords e F)
    (ha : Runs e (fun u => OptionGate.package (a u))) :
    Reach.HasOrder e (fun u => (viaPackage (o := o) (μ := μ) (b := b) (P := P u) (T := routing H u)
      (full := (finOrder (n u)).full) (hy u)
      (rep u) (H u) (a u) (hl u) (hb u)).path (orderOf rep feas u)
        (metricOf x (fun u => (H u).nonneg) u) (rep u)) := by
  have hY := funext hy
  subst Y
  exact regional_time (B := fun u => (fromPackage (o := o) (μ := μ) (b := b) (P := P u)
    (T := routing H u) (full := (finOrder (n u)).full)
    (rep u) (H u) (a u) (hl u) (hb u)).B) z hd hp rep H bound hl hu hs
    (fun _ => rfl) (Runs.const o) hf ha

end ATSP.Runtime.ReturnTime
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Prices.Compact Deletion
variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {s t : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))} {p : ∀ u, Point (Fin (n u))}
    {D : ∀ u, Finset (Fin (n u))} {c : ∀ u, DirectedMetric (Fin (n u))}
    {feas : ∀ u, PathFeasible (s u) (t u) (x u)} {P : ∀ u, ReturnPlan (feas u) (D u)}
    {w : ∀ u, Fin (l u) → Node (subdivide (s u) (t u) (x u))
      (Return.markedPrice (x u) (D u) (p u) (s u) (t u))}
    {G : ∀ u, Control (w u) (seed (P u))} {g : ∀ u, Fin (l u) → Local.Lines}
    {q : Ω → Scale.Test} {o : Bool} {μ b : ℚ}
theorem fixed_time (z : Core e x p s t) (hd : HasVertices e D) (hp : Ready e P)
    (rep : ∀ u, Representatives (x u) (D u))
    (H : ∀ u, System (terminals (s u) (t u)) (arcCost (c u)) (x u)
      (Compact.prices (p u) {s u,t u}) (p u).π)
    (bound : ∀ u a, x u a ≤ (Capacity.cap (Fintype.card (Fin (n u))) : ℚ))
    (rates : ∀ u i, Local.GenericPriced (G u) i (g u i))
    (hq : ∀ u, q u ∈ Scale.tests (Local.thresholds (G u)))
    (hb : ∀ u, (q u).1 * Return.coefficient (finOrder (n u)).full (routing H u) (D u) +
        (∑ i, Local.evaluate (g u i) (Local.thresholds (G u)) (q u) o) ≤
      μ * Return.coefficient (finOrder (n u)).full (routing H u) (D u) +
        b * unpaidTotal (P u) (Compact.prices (p u) {s u,t u}))
    (hx : OptionTape.HasGraph e (fun u => subdivide (s u) (t u) (x u)))
    (hg : OptionTape.HasRecords e G) (hf : GateTape.FeesTime e g)
    (ht : Runs e q) :
    Reach.HasOrder e (fun u => Return.Paid.path (orderOf rep feas u)
      (metricOf x (fun u => (H u).nonneg) u) (rep u)
      (Return.atTest (P := P u) (μ := μ) (b := b) (T := routing H u)
        (full := (finOrder (n u)).full) (Gate.solver standard)
        (Return.markedPrice_eq (x u) (D u) (p u) (s u) (t u)) (rep u) (H u)
        (rates u) (hq u) o (hb u))) := by
  let full := fun u => Return.enlarged_full (finOrder (n u)).full
  let edge := fun u => Return.markedEdge_price (x u) (D u) (p u) (s u) (t u)
  let sys := fun u => Return.marked_system (feas u) (H u) (D u)
  let hy := fun u => Return.markedPrice_eq (x u) (D u) (p u) (s u) (t u)
  let low := fun u => (Scale.mem_tests (hq u)).1
  let high := fun u => (Scale.mem_tests (hq u)).2.1
  have pat := GateTape.pattern_time (OptionTape.thresholds_time hx hg) ht
  have htau := (Runs.const 1).div ht.fst
  have hm := z.marks hd
  let tol := fun u => marks_toll (x u) (D u) (p u) (s u) (t u)
  have he := extended_time (n := n) hx.fst
  cases o with
  | false =>
    let r := fun u i Q => g u i Q false
    let a := fun u => Gate.factory (F := G u) (r := r u) (Gate.solver standard)
      (full u) (edge u) (sys u) (fun i => (rates u i).direct) (Local.valid_pattern (hq u))
    have ha : Runs e (fun u => OptionGate.package (a u)) :=
      OptionGate.from_records (G := G) (r := r) full edge
        (fun u => Local.valid_pattern (hq u)) sys (fun u i => (rates u i).direct)
        hx hm tol he hg pat ht.fst htau (hf id false (Runs.input e) pat)
    exact viaPackage_time (o := false) (a := a) (μ := μ) (b := b) z hd hp rep H hy
      bound high low hb ht.fst hg ha
  | true =>
    let r := fun u i Q => g u i Q true
    let mirror := fun u i => Ordered.mirror_spec (w u i)
    let back := fun u => Local.reverseControl (G u) (g := Ordered.mirror ∘ w u) (mirror u)
    let fees := fun u i => (rates u i).reverse (g := Ordered.mirror ∘ w u) (mirror u) (sys u)
    let spec := fun u => Local.reverse_system (sys u) (G u).feasible
    let valid := fun u => Local.rev_pattern (g := Ordered.mirror ∘ w u) (mirror u) (hq u)
    let a := fun u => Gate.factory (F := back u) (r := r u) (Gate.solver standard)
      (full u) (edge u) (spec u) (fees u) (valid u)
    have hback := OptionGate.reverse_time hx hg
    have ha : Runs e (fun u => OptionGate.package (a u)) :=
      OptionGate.from_records (G := back) (r := r) full edge valid spec fees
        (OptionTape.transpose_time hx) hm tol he hback pat ht.fst htau (hf id true (Runs.input e) pat)
    exact viaPackage_time (o := true) (a := a) (μ := μ) (b := b) z hd hp rep H hy
      bound high low hb ht.fst hback ha

end ATSP.Runtime.ReturnTime
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Prices.Compact Deletion

theorem solver_eq (n : ℕ) :
    Return.localSolver (finOrder n).full = Gate.solver standard := by
  exact congrArg (fun o : BoxLP.Order (Fin n) =>
    letI := o
    (Gate.solver standard : Gate.Oracle (Option (Fin n)))) (order_eq n)

theorem atTest_time : EndpointTime := by
  intro Ω R _ e n l s t x p D c feas P w G g q o μ b z hd hp rep H bound rates hq hb hx hg hf ht ho
  let path := fun u => Return.Paid.path (orderOf rep feas u)
      (metricOf x (fun u => (H u).nonneg) u) (rep u)
      (Return.atTest (P := P u) (μ := μ) (b := b) (T := routing H u)
        (full := (finOrder (n u)).full) (Return.localSolver (finOrder (n u)).full)
        (Return.markedPrice_eq (x u) (D u) (p u) (s u) (t u)) (rep u) (H u)
        (rates u) (hq u) (o u) (hb u))
  have go {Γ : Type} (f : Γ → Ω) (d : Bool) (orient : ∀ v, o (f v) = d) :
      Reach.HasOrder (fun v => e (f v)) (fun v => path (f v)) := by
    have Hf := Runs.input (fun v => e (f v))
    have low (v : Γ) : (q (f v)).1 * Return.coefficient (finOrder (n (f v))).full
          (routing H (f v)) (D (f v)) +
          (∑ i, Local.evaluate (g (f v) i) (Local.thresholds (G (f v))) (q (f v)) d) ≤
        μ * Return.coefficient (finOrder (n (f v))).full (routing H (f v)) (D (f v)) +
          b * unpaidTotal (P (f v)) (Compact.prices (p (f v)) {s (f v),t (f v)}) := by
      rw [← orient v]
      exact hb (f v)
    apply (fixed_time (o := d) (μ := μ) (b := b) (G := fun v => G (f v))
      (g := fun v => g (f v)) (q := fun v => q (f v))
      (z.base f Hf) (hd.reindex f) (hp.base f Hf) (fun v => rep (f v))
      (fun v => H (f v)) (fun v => bound (f v)) (fun v => rates (f v)) (fun v => hq (f v))
      low (hx.reindex f) (hg.reindex f) (hf.base (f := f) Hf) (ht.reindex f)).congr
    intro v
    unfold path
    dsimp only
    rw [solver_eq (n (f v))]
    have hy := orient v
    cases hy
    rfl
  apply Runs.split ho.test
  · exact go Subtype.val true (fun v => v.property)
  · exact go Subtype.val false (fun v => Bool.eq_false_iff.mpr v.property)

end ATSP.Runtime.ReturnTime
