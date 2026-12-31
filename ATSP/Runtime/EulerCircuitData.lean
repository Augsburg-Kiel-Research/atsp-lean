/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerCircuitRows

/-! # Materializing the exact numbered circulation for the ordered ledger -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.EulerCircuit
open ATSP.Machine Pricing Reach Scaled Deletion Prices.Compact


namespace Task
variable (z : Task)

abbrev flow := FlowTape.data z.C z.vIndex z.aIndex
abbrev solved :=
  Placement.solution z.C (Ordered.index z.L z.full z.D) (Ordered.wires_full z.L z.full z.D)

def table := (Compile.labels z.L z.full z.D).map z.entry

theorem lookup (a : z.A) : z.table.lookup (z.aIndex a).val = some (z.row a) := by
  suffices hh : ∀ l : List z.A, a ∈ l →
      (l.map z.entry).lookup (z.aIndex a).val = some (z.row a) from
    hh _ (Compile.labels_full z.L z.full z.D a)
  intro l hl
  induction l with
  | nil => contradiction
  | cons i l ih =>
    rw [List.map_cons,List.lookup_cons]
    by_cases h : a = i
    · subst i; simp
    · have he : (z.aIndex a).val ≠ (z.aIndex i).val :=
        fun g => h (z.aIndex.injective (Fin.ext g))
      rw [show ((z.aIndex a).val == (z.aIndex i).val) = false from by simpa using he]
      exact ih ((List.mem_cons.mp hl).resolve_left h)

theorem flow_eq (i : Fin z.arcs) :
    (z.table.lookup i.val).getD default = z.row (z.aIndex.symm i) := by
  have he := z.lookup (z.aIndex.symm i)
  rw [Equiv.apply_symm_apply] at he
  rw [he]
  rfl

theorem solved_eq (a : z.A) : FlowTape.value z.flow (z.aIndex a).val = z.solved a := by
  rw [solved,Placement.solution_eq]
  exact FlowTape.value_eq z.C z.vIndex z.aIndex a

end Task

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task}

theorem table_time (h : Readable e z) : Runs e (fun t => (z t).table) := by
  let W := fun t => (z t).wires
  let K := fun t => (z t).keys
  have left := (wires_time h).map (fun t w => (z t).entry (.inl w))
    (wire_entry (Ω := Cursor W) (z := fun u => z u.w) (w := fun u => u.item)
      h.capture (Runs.item _ _ _))
  have right := (keys_time h.order h.count).map (fun t k => (z t).entry (.inr k))
    (gate_entry (Ω := Cursor K) (z := fun u => z u.w) (k := fun u => u.item)
      h.capture (Runs.item _ _ _))
  apply (Runs.append left right).congr
  intro t
  simp only [Task.table,Compile.labels,List.map_append,List.map_map,Function.comp_def]
  rfl

theorem flow_time (h : Readable e z) : Runs e (fun t => (z t).flow) := by
  have a := table_time h
  have l := GateTape.verts h.arcs
  have v := l.map (fun t i => ((z t).table.lookup i.val).getD default)
    ((Runs.lookup a.capture (Runs.item _ _ _)).getD (.const default))
  apply (h.vertices.pair v).congr
  intro t
  exact congrArg (Prod.mk (z t).vertices) (List.map_congr_left (fun i _ => (z t).flow_eq i))

theorem solved_time (h : Readable e z) {a : ∀ t, (z t).A}
    (hi : Runs e (fun t => ((z t).aIndex (a t)).val)) :
    Runs e (fun t => (z t).solved (a t)) :=
  (FlowTape.value_time (flow_time h) hi).congr (fun _ => Task.solved_eq _ _)

end ATSP.Runtime.EulerCircuit
