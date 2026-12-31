/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGateTable

/-! # Subdivided graphs. The complete gate factory for a valid pattern

Each record contains the split, tariff and plan chosen at one node.
The internal tables of pending and completed jobs are eliminated by
the lookup equation. A low ancestor may be reevaluated for each of its
children, preserving a polynomial bound and the exact selected plan.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open GateTape (items Catalog product table read_table lookup both)
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices)
open ATSP.Machine Local Gate Deletion Scaled

section Equations
variable {m k : ℕ} {S T : Finset (V m)} {a : Amount (V m)} {Y : Prices.Shore S → ℚ}
    {f : Fin k → Node a Y} {F : Control f T} {P : Finset ℚ}
    {σ τ : ℚ} {r : Fin k → Line} {edge : V m → V m → ℚ} {L : List (V m)}
    {c : DirectedMetric (V m)} {π : V m → ℚ}

def siteRecord (u : Ordered.Package F P σ τ r) (j : Fin k) :=
  (OptionTape.vector (u.D.φ j),rates (u.a j),plan (u.D.p j))

def package (u : Ordered.Package F P σ τ r) :=
  (List.finRange k).map (siteRecord u)

attribute [local irreducible] Gate.chooseSite

theorem factory_eq (o : Oracle (V m)) (full : ∀ i, i ∈ L) (he : edge = ATSP.Path.toll Y)
    (v : ValidPattern F P σ τ) (sys : Prices.System 0 (Prices.arcCost c) a Y π)
    (hr : ∀ i, Oriented F i (r i)) (j : Fin k) :
    siteRecord (Gate.factory o full he sys hr v) j =
      ticket (pick o (fun i => data_spec full sys.nonneg he (f i)) v sys hr j) := by
  let z := fun i => data_spec full sys.nonneg he (f i)
  let t := fun i => Gate.chooseSite o (z i) v (hr i) (pending o z v sys hr)
  change ticket ((Gate.tabulate t).read j).val = ticket (t j).val
  rw [Gate.read_eq]

end Equations

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {B D : ∀ u, Finset (V (n u))} {x : ∀ u, Amount (V (n u))}
    {y : ∀ u, Prices.Shore (B u) → ℚ} {w : ∀ u, Fin (l u) → Node (x u) (y u)}
    {G : ∀ u, Control (w u) (D u)} {I J : ∀ u, Fin (l u)}
    {Z : ∀ u, Fin (l u) → Data (V (n u))}
    {s t : Ω → ℚ} {Q : Ω → Finset ℚ} {r : ∀ u, Fin (l u) → Line}
    {c : ∀ u, DirectedMetric (V (n u))} {π : ∀ u, V (n u) → ℚ}
    {edge : ∀ u, V (n u) → V (n u) → ℚ} {L : ∀ u, List (V (n u))}

theorem factory_time (full : ∀ u i, i ∈ L u)
    (he : ∀ u, edge u = ATSP.Path.toll (y u))
    (v : ∀ u, ValidPattern (G u) (Q u) (s u) (t u))
    (sys : ∀ u, Prices.System 0 (Prices.arcCost (c u)) (x u) (y u) (π u))
    (hr : ∀ u i, Oriented (G u) i (r u i))
    (hg : Runs e (fun u => schedule (G u)))
    (hn : Runs e (fun u => nodes (w u)
      (fun i => data (L u) (edge u) (w u i)) (r u) (Q u) (s u) (t u)))
    (hq : HasSet e (fun _ => Function.Embedding.refl ℚ) Q) :
    Runs e (fun u => package
      (Gate.factory (oracle (n u)) (full u) (he u) (sys u) (hr u) (v u))) := by
  let L := fun u => List.finRange (l u)
  have hi := Runs.item L e (fun _ => Fin.val)
  refine Scan.map (GateTape.verts (n := l) hg.fst) _ ?_
  have h := pick_time (Ω := Cursor L) (J := fun u => u.item)
    (fun u i => data_spec (full u.w) (sys u.w).nonneg (he u.w) (w u.w i))
    (fun u => v u.w) (fun u => sys u.w) (fun u => hr u.w)
    hg.capture hn.capture hq.capture hi
  exact h.congr fun u => (factory_eq _ (full u.w) (he u.w) (v u.w) (sys u.w) (hr u.w) u.item).symm

end ATSP.Runtime.OptionGate
