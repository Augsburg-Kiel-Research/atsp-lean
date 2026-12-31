/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGateForms

/-! # Subdivided graphs. The complete offer matrix, including all signed rows -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open GateTape (items Catalog product table read_table lookup both stock_time)
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices)
open ATSP.Machine Local Scaled OfferLP

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {z : ∀ x, Input (V (n x))}

theorem target_time (hz : Runs e (fun x => record (z x))) :
    Runs e (fun x => (z x).mode.target) := by
  apply hz.snd.snd.snd.fst.snd.snd.fst.congr
  intro x
  simp only [record]
  cases (z x).mode <;> rfl

theorem last_time (hz : Runs e (fun x => record (z x))) (b : Option Bool) :
    Runs e (fun x => render ((z x).row (.inr (.inr (.inr (.inr b)))))) := by
  have t := Runs.item (fun x => items (Col (V (n x)))) e (fun _ => col)
  have st : ByCol e (n := n) (fun x => OfferLP.stock (z x).mode) :=
    (stock_time hz.snd.snd.snd.fst.capture t).congr fun _ => stock_eq _ _
  rcases b with _|(_|_)
  · exact (bill_time hz).pair hz.snd.snd.snd.snd.snd.snd.fst
  · exact (Scan.map (columns (n := n) hz.fst)
      (fun x => -OfferLP.stock (z x).mode) st.neg).pair (target_time hz).neg
  · exact (Scan.map (columns (n := n) hz.fst)
      (fun x => OfferLP.stock (z x).mode) st).pair (target_time hz)

abbrev Formatter (e : Ω → R) {n : Ω → ℕ} (z : ∀ x, Input (V (n x)))
    {I : Ω → Type} [∀ x, BoxLP.Order (I x)] (r : ∀ x, I x → Row (V (n x))) :=
  Catalog e (fun x i => render ((z x).row (r x i)))

theorem port_rows (hz : Runs e (fun x => record (z x))) :
    Formatter e z (I := fun x => Port (V (n x)) × Bool × Bool)
      (fun _ p => .inr (.inr (.inl p))) := by
  let l := fun x => items (Port (V (n x)))
  apply (ports (n := n) hz.fst).bind
    (fun _ q => (items (Bool × Bool)).map (fun i => (q,i)))
  unfold Scan; simp only [List.map_map,Function.comp_def]
  exact Runs.mapConst _ fun i _ =>
    port_box (p := fun u : Cursor l => u.item) hz.capture (Runs.item _ _ _) i

theorem gate_rows (hz : Runs e (fun x => record (z x))) :
    Formatter e z (I := fun x => G (V (n x)) × Bool × Bool)
      (fun _ p => .inr (.inr (.inr (.inl p)))) := by
  let l := fun x => items (G (V (n x)))
  apply (gates (n := n) hz.fst).bind
    (fun _ q => (items (Bool × Bool)).map (fun i => (q,i)))
  unfold Scan; simp only [List.map_map,Function.comp_def]
  exact Runs.mapConst _ fun i _ =>
    gate_box (g := fun u : Cursor l => u.item) hz.capture (Runs.item _ _ _) i

theorem rows_time (hz : Runs e (fun x => record (z x))) :
    Formatter e z (I := fun x => Row (V (n x))) (fun _ i => i) := by
  let l := fun x => items (Col (V (n x)))
  have ht := Runs.item l e (fun _ => col)
  have hj := columns (n := n) hz.fst
  refine both ?_ (both ?_ (both (port_rows hz) (both (gate_rows hz) ?_)))
  · exact hj.map _ (single_time (j := fun u : Cursor l => u.item) hz.capture ht)
  · exact hj.map _ (support_time (j := fun u : Cursor l => u.item) hz.capture ht)
  · exact Runs.mapConst (items (Option Bool)) (fun b _ => last_time hz b)

end ATSP.Runtime.OptionGate
