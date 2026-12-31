/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionPickerVisit

/-! # Selecting the first feasible walk with its affine line -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape.ShortPick
open ATSP.Machine ATSP.Path ATSP.Certificate.Tour
open Decision (HasGeometry HasLabels model point checkGeometry checkPorts normalized Distances)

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

theorem select_time (hW : HasLabels e (fun t => arcKey (n t)) (fun t => regionKey (T t)) W)
    (hZ : HasLabels e (fun t => arcKey (n t)) (fun t => regionKey (T t)) Z)
    (hG : HasGeometry e (fun t => regionKey (T t)) G)
    (hφ : HasGraph e φ) (hb : Runs e book) (ha : HasFamily e A) (ht : HasVertices e T)
    (hd : Runs e d) (hq : HasSet e (fun _ => Pricing.number) Q) (o : Bool)
    (hc : Scan e C (fun _ => candidateCode)) :
    Runs e (fun t => (select (W t) (Z t) (G t) (book t) (A t) (d t) (φ t) (Q t) o (C t)).map stamp) := by
  let f := fun t => good (x := x t) (W t) (Z t) (G t) (book t) (A t) (d t)
  let z := read C e (fun _ => candidateCode)
  have he : Runs z (fun t => e t.w) := (Runs.input _).fst
  have h := hc.filter f (good_time (e := z) (W := fun t => W t.w) (Z := fun t => Z t.w)
    (G := fun t => G t.w) (A := fun t => A t.w) (x := fun t => x t.w)
    (T := fun t => T t.w) (H := fun t => t.item)
    (hW.base he) (hZ.base he) (hG.base he) hφ.fst.capture hb.capture ha.capture
    hd.capture (Runs.item _ _ _))
  let r := read (fun t => (C t).filter (f t)) e (fun _ => candidateCode)
  have hr : Runs r (fun t => e t.w) := (Runs.input _).fst
  have ht' := visit_time (e := r) (W := fun t => W t.w) (Z := fun t => Z t.w)
    (G := fun t => G t.w) (A := fun t => A t.w) (x := fun t => x t.w)
    (T := fun t => T t.w) (H := fun t => t.item) (φ := fun t => φ t.w)
    (Q := fun t => Q t.w) (hW.base hr) (hZ.base hr) (hG.base hr) hφ.capture
    hb.capture ha.capture ht.capture hd.capture hq.capture o (Runs.item _ _ _)
  have rows := h.map (fun t => stamp ∘ visit (W t) (Z t) (G t)
    (book t) (A t) (d t) (φ t) (Q t) o) ht'
  apply (Runs.atIndex rows (.const 0)).congr
  intro t
  dsimp only
  rw [← List.head?_eq_getElem?,List.head?_map,List.head?_filter,select,Option.map_map]

end ATSP.Runtime.OptionTape.ShortPick
