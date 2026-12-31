/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerTrials

/-!
# Guarding the raw search

Only the successful branch constructs profiles. The three validity checks
are evaluated on every input, including malformed blocks and flows.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1200000
@[expose] public section
namespace ATSP.Runtime.Decision
open ATSP.Machine Pricing Reach Prices.Compact ATSP.Certificate.Tour Process.Journal Rank

variable {s : Scales.Row}

def usingTables {m : ℕ} {x : Amount (Fin m)} {T : Finset (Fin m)}
    (hs : Table.Bounds s) (p : Point (Fin m)) (B S : Finset (Fin m)) (d y : ℚ)
    (C : List (Local.Candidate x T)) (vs : List T)
    (G : Option (Table.Geometry T))
    (L W : Option (Table.Labels (Fin m × Fin m) T s)) : Option (Trial x T) := do
  let g ← G
  let l ← L
  let w ← W
  (trials C vs).find? (accepts hs l w g p B S d y)

private theorem skipped {m : ℕ} {x : Amount (Fin m)} {T : Finset (Fin m)}
    (hs : Table.Bounds s) (p : Point (Fin m)) (B S : Finset (Fin m)) (d y : ℚ)
    (C : List (Local.Candidate x T)) (vs : List T)
    (G : Option (Table.Geometry T))
    (L W : Option (Table.Labels (Fin m × Fin m) T s))
    (h : ¬ (G.isSome && L.isSome && W.isSome) = true) :
    answer (usingTables hs p B S d y C vs G L W) = none := by
  cases G <;> cases L <;> cases W <;> first | rfl | exact (h rfl).elim

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x φ : ∀ t, Amount (Fin (n t))} {B S T : ∀ t, Finset (Fin (n t))}
    {p : ∀ t, Point (Fin (n t))} {D : ∀ t, T t → T t → ℚ} {i : ∀ t, T t}
    {L : ∀ t, List (Fin (n t))} {C : ∀ t, List (Local.Candidate (x t) (T t))}
    {d y : Ω → ℚ}

theorem geometry_present (full : ∀ t i, i ∈ L t) (hl : HasOrder e L) (ht : HasVertices e T)
    (hD : Distances e (fun t => regionKey (T t)) D) :
    Runs e (fun t => (checkGeometry (L t) (full t) (T t) (D t)).isSome) := by
  apply (hD.valid (vertices_time ht hl) (fun t => vertices_full (full t))).congr
  intro t
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,checkGeometry]
  split
  · next h => exact ⟨fun _ => rfl,fun _ => h⟩
  · next h => exact ⟨fun k => (h k).elim,fun k => by contradiction⟩

theorem geometry_of_success (full : ∀ t i, i ∈ L t) (hl : HasOrder e L) (ht : HasVertices e T)
    (hD : Distances e (fun t => regionKey (T t)) D) {G : ∀ t, Table.Geometry (T t)}
    (h : ∀ t, checkGeometry (L t) (full t) (T t) (D t) = some (G t)) :
    HasGeometry e (fun t => regionKey (T t)) G := by
  have valid (t) : ∀ i j, 0 ≤ D t i j ∧ D t i j ≤ 1 := by
    have hh := h t
    rw [checkGeometry] at hh
    split at hh
    · assumption
    contradiction
  have eq (t) := Option.some.inj ((h t).symm.trans (checkGeometry_eq _ _ _ _ (valid t)))
  rw [funext eq]
  exact hD.geometry_time (vertices_time ht hl) (fun t => vertices_full (full t)) valid

theorem tables_time (hs : Table.Bounds s) (full : ∀ t i, i ∈ L t) (hl : HasOrder e L)
    (hx : HasGraph e x) (hφ : HasGraph e φ) (hp : HasHeights e p) (hb : HasVertices e B)
    (hS : HasVertices e S) (ht : HasVertices e T) (hi : Runs e (fun t => (i t).val.val))
    (hd : Runs e d) (hy : Runs e y) (hc : Scan e C (fun _ => candidateCode))
    (hD : Distances e (fun t => regionKey (T t)) D) :
    Runs e (fun t => answer (usingTables hs (p t) (B t) (S t) (d t) (y t) (C t)
      (vertices (T t) (L t)) (checkGeometry (L t) (full t) (T t) (D t))
      (checkPorts (x t) (φ t) (T t) (i t) s)
      (checkPorts (rev (x t)) (rev (φ t)) (T t) (i t) s))) := by
  let G := fun t => checkGeometry (L t) (full t) (T t) (D t)
  let A := fun t => checkPorts (x t) (φ t) (T t) (i t) s
  let W := fun t => checkPorts (rev (x t)) (rev (φ t)) (T t) (i t) s
  let ok := fun t => (G t).isSome && (A t).isSome && (W t).isSome
  have revx := EulerPaths.transpose_time hx
  have revφ := EulerPaths.transpose_time hφ
  have good : Runs e ok := ((geometry_present full hl ht hD).and
    (port_time s i hx hφ ht)).and (port_time s i revx revφ ht)
  apply Runs.split good.test
  · let Q := {t // ok t = true}
    let f : Q → Ω := Subtype.val
    have truth (q : Q) : ((G (f q)).isSome = true ∧ (A (f q)).isSome = true) ∧
        (W (f q)).isSome = true :=
      (Bool.and_eq_true _ _).mp q.property |>.imp_left (Bool.and_eq_true _ _).mp
    choose g hg using fun q : Q => Option.isSome_iff_exists.mp (truth q).1.1
    choose a ha using fun q : Q => Option.isSome_iff_exists.mp (truth q).1.2
    choose w hw using fun q : Q => Option.isSome_iff_exists.mp (truth q).2
    have geom := geometry_of_success (T := fun q => T (f q)) (D := fun q => D (f q))
      (fun q => full (f q)) (hl.reindex f) (ht.reindex f)
      (hD.base (p := f) (Runs.input (fun q => e (f q)))) hg
    have left := labels_time (s := s) (i := fun q => i (f q))
      (hx.reindex f) (hφ.reindex f) (ht.reindex f) (hi.reindex f) ha
    have right := labels_time (s := s) (i := fun q => i (f q))
      (revx.reindex f) (revφ.reindex f) (ht.reindex f) (hi.reindex f) hw
    apply (search_time (C := fun q => C (f q))
      (vs := fun q => vertices (T (f q)) (L (f q))) hs left right geom
      (hy.reindex f) (hp.reindex f) (hb.reindex f) (hS.reindex f) (ht.reindex f)
      (hd.reindex f) (hc.reindex f) ((vertices_time ht hl).reindex f)).congr
    intro q
    change _ = answer (usingTables hs _ _ _ _ _ _ _ (G (f q)) (A (f q)) (W (f q)))
    rw [hg,ha,hw]
    rfl
  · exact (Runs.const none).congr (fun t => (skipped hs (p t) (B t) (S t) (d t) (y t)
      (C t) (vertices (T t) (L t)) (G t) (A t) (W t) t.property).symm)

end ATSP.Runtime.Decision
