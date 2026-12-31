/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeTariffSearch

/-! # The retained tariff when geometry and both port tables are present -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Decision
open ATSP.Machine Pricing Reach Prices.Compact ATSP.Certificate.Tour Process.Journal Rank

variable {s : Scales.Row}

def tariffTables {m : ℕ} {x : Amount (Fin m)} {T : Finset (Fin m)}
    (hs : Table.Bounds s) (p : Point (Fin m)) (B S : Finset (Fin m)) (d y : ℚ)
    (φ : Amount (Fin m)) (P : Finset ℚ) (o : Bool)
    (C : List (Local.Candidate x T)) (vs : List T)
    (G : Option (Table.Geometry T))
    (L W : Option (Table.Labels (Fin m × Fin m) T s)) : Option (ℚ × ℚ) := do
  let g ← G
  let l ← L
  let w ← W
  ((trials C vs).find? (accepts hs l w g p B S d y)).map (tariff hs l w g p B S d φ P o)

private theorem no_tariff {m : ℕ} {x : Amount (Fin m)} {T : Finset (Fin m)}
    (hs : Table.Bounds s) (p : Point (Fin m)) (B S : Finset (Fin m)) (d y : ℚ)
    (φ : Amount (Fin m)) (P : Finset ℚ) (o : Bool)
    (C : List (Local.Candidate x T)) (vs : List T)
    (G : Option (Table.Geometry T))
    (L W : Option (Table.Labels (Fin m × Fin m) T s))
    (h : ¬ (G.isSome && L.isSome && W.isSome) = true) :
    tariffTables hs p B S d y φ P o C vs G L W = none := by
  cases G <;> cases L <;> cases W <;> first | rfl | exact (h rfl).elim

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x φ : ∀ t, Amount (Fin (n t))} {B S T : ∀ t, Finset (Fin (n t))}
    {p : ∀ t, Point (Fin (n t))} {D : ∀ t, T t → T t → ℚ} {i : ∀ t, T t}
    {L : ∀ t, List (Fin (n t))} {C : ∀ t, List (Local.Candidate (x t) (T t))}
    {d y : Ω → ℚ} {P : Ω → Finset ℚ}

theorem tariff_tables_time (hs : Table.Bounds s) (full : ∀ t i, i ∈ L t) (hl : HasOrder e L)
    (hx : HasGraph e x) (hφ : HasGraph e φ) (hp : HasHeights e p) (hb : HasVertices e B)
    (hS : HasVertices e S) (ht : HasVertices e T) (hi : Runs e (fun t => (i t).val.val))
    (hd : Runs e d) (hy : Runs e y) (hc : Scan e C (fun _ => candidateCode))
    (hD : Distances e (fun t => regionKey (T t)) D)
    (hP : HasSet e (fun _ => number) P) (o : Bool) :
    Runs e (fun t => tariffTables hs (p t) (B t) (S t) (d t) (y t) (φ t) (P t) o (C t)
      (vertices (T t) (L t)) (checkGeometry (L t) (full t) (T t) (D t))
      (checkPorts (x t) (φ t) (T t) (i t) s)
      (checkPorts (rev (x t)) (rev (φ t)) (T t) (i t) s)) := by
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
    apply (tariff_search_time (C := fun q => C (f q))
      (vs := fun q => vertices (T (f q)) (L (f q))) hs left right geom
      (hy.reindex f) (hp.reindex f) (hb.reindex f) (hS.reindex f) (ht.reindex f)
      (hd.reindex f) (hc.reindex f) ((vertices_time ht hl).reindex f)
      (hφ.reindex f) (hP.reindex f) o).congr
    intro q
    change _ = tariffTables hs _ _ _ _ _ _ _ o _ _ (G (f q)) (A (f q)) (W (f q))
    rw [hg,ha,hw]
    rfl
  · exact (Runs.const none).congr (fun t => (no_tariff hs (p t) (B t) (S t) (d t) (y t) (φ t) (P t) o
      (C t) (vertices (T t) (L t)) (G t) (A t) (W t) t.property).symm)

end ATSP.Runtime.Decision
