/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGateRows

/-! # Subdivided graphs. The uniform local offer solver

The machine constructs every coefficient, calculates the width,
solves the signed system, and returns a flag followed by the plan
coordinates. A false flag certifies infeasibility of this branch. -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open GateTape (items Catalog product table read_table lookup both Record)
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices)
open ATSP.Machine Local Scaled OfferLP BoxLP Turing.MultiTapeTM

variable {m : ℕ}

def request (z : Input (V m)) :=
  Tape.query inferInstance inferInstance z.matrix z.rhs z.width

def plan {cap : Port (V m) → ℚ} {τ : ℚ} (p : Plan cap τ) :=
  (items (Col (V m))).map (vector p)

def output (z : Input (V m)) :=
  match solve standard z with
  | none => (false,[])
  | some p => (true,plan p)

theorem output_eq (z : Input (V m)) : Tape.solve (request z) = output z := by
  rw [request,Tape.solve_eq]
  change Tape.response inferInstance (raw standard z) = _
  rcases solve_spec standard z with ⟨p,hp,_,hv⟩|⟨he,h⟩
  · rw [hv,output,hp]
    rfl
  · have hh : raw standard z = none := by
      cases h' : raw standard z with
      | none => rfl
      | some u => exact False.elim (h ⟨_,(raw_sound h').fits⟩)
    rw [hh,output,he]
    rfl

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {z : ∀ x, Input (V (n x))}

theorem rhs_time (hz : Runs e (fun x => record (z x))) :
    Runs e (fun x => (items (Row (V (n x)))).map (z x).rhs) := by
  apply (Runs.select (rows_time hz) (fun _ i => i.2) Runs.slot.snd).congr
  intro x
  rw [List.map_map]; rfl

theorem width_time (hz : Runs e (fun x => record (z x))) :
    Runs e (fun x => (z x).width) := by
  have b := (bill_time hz).call Flat.width_time
  have r := (rhs_time hz).call Flat.width_time
  have u := (b.leN r).branch r b
  apply (((Runs.const 1).leN u).branch u (.const 1)).congr
  intro x
  simp only [items,Pricing.width_order,Input.width,max_def]

theorem request_time (hz : Runs e (fun x => record (z x))) :
    Runs e (fun x => request (z x)) := by
  refine ((Scan.count (columns (n := n) hz.fst)).pair (width_time hz)).pair
    (Runs.pair ?_ (rhs_time hz))
  apply (Runs.select (rows_time hz) (fun _ i => i.1) Runs.slot.fst).congr
  intro x
  rw [List.map_map]; rfl

theorem raw_time (hz : Runs e (fun x => record (z x))) :
    Runs e (fun x => Tape.response inferInstance (raw standard (z x))) := by
  apply ((request_time hz).call Tape.solve_time).congr
  intro x
  rw [request,Tape.solve_eq]
  rfl

theorem solve_time (hz : Runs e (fun x => record (z x))) :
    Runs e (fun x => output (z x)) :=
  ((request_time hz).call Tape.solve_time).congr fun x => output_eq (z x)

theorem nonempty_time (hz : Runs e (fun x => record (z x))) :
    Runs e (fun x => (solve standard (z x)).isSome) := by
  apply (solve_time hz).fst.congr
  intro x
  rw [output]
  cases solve standard (z x) <;> rfl

theorem plan_time (hz : Runs e (fun x => record (z x)))
    (p : ∀ x, Plan (z x).cap (z x).τ) (hp : ∀ x, solve standard (z x) = some (p x)) :
    Runs e (fun x => plan (p x)) := by
  apply (solve_time hz).snd.congr
  intro x
  rw [output,hp]

theorem gate_solver :
    ∃ f : Record → Bool × List ℚ, ComputableInPolyTime f code code ∧
      ∀ (m : ℕ) (z : Input (V m)),
        (f (record z) = (false,[]) ∧ ¬∃ p, z.Fits p) ∨
        ∃ p, f (record z) = (true,plan p) ∧ solve standard z = some p ∧ z.Fits p := by
  let Ω := (m : ℕ) × Input (V m)
  have h := Runs.input (fun x : Ω => record x.2)
  obtain ⟨f,hf,he⟩ := solve_time (Ω := Ω) (n := fun x => x.1) (z := fun x => x.2) h
  refine ⟨f,hf,fun m z => ?_⟩
  rw [show f (record z) = output z from he ⟨m,z⟩]
  rcases solve_spec standard z with ⟨p,hp,fit,_⟩|⟨he,h⟩
  · exact .inr ⟨p,by rw [output,hp],hp,fit⟩
  · exact .inl ⟨by rw [output,he],h⟩

end ATSP.Runtime.OptionGate
