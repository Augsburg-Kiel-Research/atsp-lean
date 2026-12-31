/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGateSite

/-! # Subdivided graphs. Uniform evaluation of an arbitrary gate, including lookup of its active ancestor -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open GateTape (items Catalog product table read_table lookup both)
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices)
open ATSP.Machine Local Gate Deletion Scaled

def nodes {m k : ℕ} {S : Finset (V m)} {a : Amount (V m)} {Y : Prices.Shore S → ℚ}
    (f : Fin k → Node a Y) (d : Fin k → Data (V m)) (r : Fin k → Line)
    (P : Finset ℚ) (σ τ : ℚ) :=
  (List.finRange k).map fun i => node (f i) (d i) σ τ (evalAt (r i) P σ)

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {B D : ∀ u, Finset (V (n u))} {x : ∀ u, Amount (V (n u))}
    {y : ∀ u, Prices.Shore (B u) → ℚ} {w : ∀ u, Fin (l u) → Node (x u) (y u)}
    {G : ∀ u, Control (w u) (D u)} {I J : ∀ u, Fin (l u)}
    {Z : ∀ u, Fin (l u) → Data (V (n u))}
    {s t : Ω → ℚ} {Q : Ω → Finset ℚ} {r : ∀ u, Fin (l u) → Line}
    {c : ∀ u, DirectedMetric (V (n u))} {π : ∀ u, V (n u) → ℚ}

theorem node_time
    (hn : Runs e (fun u => nodes (w u) (Z u) (r u) (Q u) (s u) (t u)))
    (hi : Runs e (fun u => (I u).val)) :
    Runs e (fun u => node (w u (I u)) (Z u (I u)) (s u) (t u) (evalAt (r u (I u)) (Q u) (s u))) :=
  (hn.get hi (fun u => by simp [nodes])).congr fun _ => by simp [nodes]

attribute [local irreducible] Gate.active ActivePlan.stopped pick

theorem decision_time
    (hz : ∀ u i, Valid (w u i) (Z u i))
    (v : ∀ u, ValidPattern (G u) (Q u) (s u) (t u))
    (sys : ∀ u, Prices.System 0 (Prices.arcCost (c u)) (x u) (y u) (π u))
    (hr : ∀ u i, Oriented (G u) i (r u i))
    (hg : Runs e (fun u => schedule (G u)))
    (hn : Runs e (fun u => nodes (w u) (Z u) (r u) (Q u) (s u) (t u)))
    (hq : HasSet e (fun _ => Function.Embedding.refl ℚ) Q)
    (hi : Runs e (fun u => (I u).val)) (ha : ∀ u, Awake (G u) (low (G u) (Q u)) (I u)) :
    Runs e (fun u => prepared (Gate.active (oracle (n u)) (hz u (I u)) (v u)
      ((hr u (I u)).live (v u) (sys u) (ha u)))) :=
  active_time (fun u => hz u (I u)) v (fun u => (hr u (I u)).live (v u) (sys u) (ha u))
    (node_time hn hi) (entry_time hg hi).fst hq

theorem pick_time
    (hz : ∀ u i, Valid (w u i) (Z u i))
    (v : ∀ u, ValidPattern (G u) (Q u) (s u) (t u))
    (sys : ∀ u, Prices.System 0 (Prices.arcCost (c u)) (x u) (y u) (π u))
    (hr : ∀ u i, Oriented (G u) i (r u i))
    (hg : Runs e (fun u => schedule (G u)))
    (hn : Runs e (fun u => nodes (w u) (Z u) (r u) (Q u) (s u) (t u)))
    (hq : HasSet e (fun _ => Function.Embedding.refl ℚ) Q)
    (hj : Runs e (fun u => (J u).val)) :
    Runs e (fun u => ticket (pick (oracle (n u)) (hz u) (v u) (sys u) (hr u) (J u))) := by
  let L := fun u => enabled (G u) (J u) (Q u) false = true
  refine Runs.split (enabled_time hg hq hj).test ?_ ?_
  · have ha (u : Subtype L) := enabled_eq.mp u.property
    have hu := decision_time (Ω := Subtype L) (I := fun u => J u)
      (fun u => hz u) (fun u => v u) (fun u => sys u) (fun u => hr u)
      (hg.reindex Subtype.val) (hn.reindex Subtype.val) (hq.reindex Subtype.val)
      (hj.reindex Subtype.val) ha
    apply (((entry_time hg hj).fst.snd.reindex Subtype.val).pair hu.snd).congr
    intro u
    rw [pick_awake _ _ _ _ _ (ha u)]
    rfl
  · have off (u : {u // ¬L u}) : ¬Awake (G u) (low (G u) (Q u)) (J u) :=
      mt enabled_eq.mpr u.property
    choose i hi using fun u => shut_exists (off u)
    have hi' := ancestor_time (Ω := {u // ¬L u}) (I := i)
      (hg.reindex Subtype.val) (hq.reindex Subtype.val) (hj.reindex Subtype.val) hi
    have hu := decision_time (Ω := {u // ¬L u}) (I := i)
      (fun u => hz u) (fun u => v u) (fun u => sys u) (fun u => hr u)
      (hg.reindex Subtype.val) (hn.reindex Subtype.val) (hq.reindex Subtype.val)
      hi' (fun u => (hi u).1)
    have hs := stopped_time (Ω := {u // ¬L u}) (I := i) (J := fun u => J u)
      (fun u => Gate.active (oracle (n u)) (hz u (i u)) (v u)
        ((hr u (i u)).live (v u) (sys u) (hi u).1))
      (fun u => hz u (J u)) (fun u => v u) hi (fun u => hr u (J u))
      ((node_time hn hj).reindex Subtype.val) hu
    exact hs.congr fun u => congrArg ticket
      (pick_stopped (oracle _) (hz u) (v u) (sys u) (hr u) (hi u)).symm

end ATSP.Runtime.OptionGate
