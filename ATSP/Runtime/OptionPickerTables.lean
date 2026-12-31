/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionPickerSelect

/-! # Partial model construction and successful evaluation -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape.ShortPick
open ATSP.Machine ATSP.Path ATSP.Certificate.Tour
open Decision (HasGeometry HasLabels model point checkGeometry checkPorts normalized Distances)
open Rank
open Decision (vertices_full checkGeometry_eq)

section
variable {m : ℕ} {S T : Finset (V m)} {x φ : Amount (V m)}
    {Y : Prices.Shore ({none} : Finset (V m)) → ℚ} {L : List (V m)}
    {edge : V m → V m → ℚ} {As : List (Finset (V m))} {book : Pricing.Ledger}

variable (book : Pricing.Ledger) (A : Finset (Finset (V m))) (d : ℚ) (φ : Amount (V m))
    (Q : Finset ℚ) (o : Bool) (C : List (Local.Candidate x T)) (G : Option (Table.Geometry T))
    (U W : Option (Table.Labels (V m × V m) T Short.row))

def tables : Option (Result m) := do
  let g ← G
  let u ← U
  let w ← W
  select u w g book A d φ Q o C

private theorem absent (h : ¬ (G.isSome && U.isSome && W.isSome) = true) :
    tables book A d φ Q o C G U W = none := by
  cases G <;> cases U <;> cases W <;> first | rfl | exact (h rfl).elim
end

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x φ : ∀ t, Amount (V (n t))} {S T : ∀ t, Finset (V (n t))}
    {A : ∀ t, Finset (Finset (V (n t)))} {As : ∀ t, List (Finset (V (n t)))}
    {d : Ω → ℚ} {v : ∀ t, V (n t)} {l L : ∀ t, List (V (n t))}
    {edge : ∀ t, V (n t) → V (n t) → ℚ} {book : Ω → Pricing.Ledger}
    {Q : Ω → Finset ℚ} {H : ∀ t, Local.Candidate (x t) (T t)}
    {W Z : ∀ t, Table.Labels (V (n t) × V (n t)) (T t) Short.row}
    {G : ∀ t, Table.Geometry (T t)}
variable {C : ∀ t, List (Local.Candidate (x t) (T t))}
    {i : ∀ t, T t} {q : ∀ t, V (n t) × V (n t)}
variable {D : ∀ t, T t → T t → ℚ}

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



theorem tables_time (full : ∀ t i, i ∈ L t) (hl : HasOrder e L) (hx : HasGraph e x)
    (hφ : HasGraph e φ) (hb : Runs e book) (ha : HasFamily e A) (ht : HasVertices e T)
    (hd : Runs e d) (hq : HasSet e (fun _ => Pricing.number) Q) (o : Bool)
    (hi : Runs e (fun t => vertex (n t) (i t).val))
    (hc : Scan e C (fun _ => candidateCode))
    (hD : Distances e (fun t => regionKey (T t)) D) :
    Runs e (fun t => (tables (book t) (A t) (d t) (φ t) (Q t) o (C t)
      (checkGeometry (L t) (full t) (T t) (D t))
      (checkPorts (x t) (φ t) (T t) (i t) Short.row)
      (checkPorts (rev (x t)) (rev (φ t)) (T t) (i t) Short.row)).map stamp) := by
  let G := fun t => checkGeometry (L t) (full t) (T t) (D t)
  let A := fun t => checkPorts (x t) (φ t) (T t) (i t) Short.row
  let W := fun t => checkPorts (rev (x t)) (rev (φ t)) (T t) (i t) Short.row
  let ok := fun t => (G t).isSome && (A t).isSome && (W t).isSome
  have revx := transpose_time hx
  have revφ := transpose_time hφ
  have good : Runs e ok := ((geometry_present full hl ht hD).and
    (port_time Short.row i hx hφ ht)).and (port_time Short.row i revx revφ ht)
  apply Runs.split good.test
  · let Q := {t // ok t = true}
    let f : Q → Ω := Subtype.val
    have truth (q : Q) : ((G (f q)).isSome = true ∧ (A (f q)).isSome = true) ∧
        (W (f q)).isSome = true :=
      (Bool.and_eq_true _ _).mp q.property |>.imp_left (Bool.and_eq_true _ _).mp
    choose g hg using fun q : Q => Option.isSome_iff_exists.mp (truth q).1.1
    choose a haa using fun q : Q => Option.isSome_iff_exists.mp (truth q).1.2
    choose w hw using fun q : Q => Option.isSome_iff_exists.mp (truth q).2
    have geom := geometry_of_success (T := fun q => T (f q)) (D := fun q => D (f q))
      (fun q => full (f q)) (hl.reindex f) (ht.reindex f)
      (hD.base (p := f) (Runs.input (fun q => e (f q)))) hg
    have left := labels_time (s := Short.row) (i := fun q => i (f q))
      (hx.reindex f) (hφ.reindex f) (ht.reindex f) (hi.reindex f) haa
    have right := labels_time (s := Short.row) (i := fun q => i (f q))
      (revx.reindex f) (revφ.reindex f) (ht.reindex f) (hi.reindex f) hw
    apply (select_time (C := fun q => C (f q)) left right geom
      (hφ.reindex f) (hb.reindex f) (ha.reindex f) (ht.reindex f) (hd.reindex f)
      (hq.reindex f) o (hc.reindex f)).congr
    intro q
    change _ = (tables _ _ _ _ _ o _ (G (f q)) (A (f q)) (W (f q))).map stamp
    rw [hg,haa,hw]
    rfl
  · apply (Runs.const none).congr
    intro t
    rw [absent _ _ _ _ _ _ _ (G t) (A t) (W t) t.property]
    rfl

end ATSP.Runtime.OptionTape.ShortPick
