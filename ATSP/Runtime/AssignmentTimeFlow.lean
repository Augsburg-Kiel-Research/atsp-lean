/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.AssignmentTimeRows

/-! # The uniform circulation algorithm on arc records

Point queries return original arc flows, including their lower bounds.
The algorithm works for every numbered circuit, also with parallel arcs. -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.FlowTape
open ATSP.Machine Network

variable {U E : Type*} [Fintype E] {m l : ℕ} (C : Circuit U E)
    (u : U ≃ Fin m) (a : E ≃ Fin l) [DecidableEq U]

theorem build_eq : build (data C u a) = Flow.instanceOf C (Flow.numbering u a) := by
  rw [build,size_data,length_data]
  unfold dense Flow.instanceOf Flow.indexed
  congr 1
  · funext i j
    obtain ⟨v,rfl⟩ := (Flow.numbering u a).surjective i
    obtain ⟨w,rfl⟩ := (Flow.numbering u a).surjective j
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,cap_eq]
  · funext i j
    obtain ⟨v,rfl⟩ := (Flow.numbering u a).surjective i
    obtain ⟨w,rfl⟩ := (Flow.numbering u a).surjective j
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,cost_eq]
  · funext i
    obtain ⟨v,rfl⟩ := (Flow.numbering u a).surjective i
    rw [Equiv.symm_apply_apply,balance_eq]

def value (d : Input) (i : ℕ) :=
  let v := arc d (d.1 + i)
  v.2.2.1 + (run d)[v.1 * (d.1 + d.2.length) + (d.1+i) + 1]?.getD 0

theorem value_eq [Fintype U] (v : E) :
    value (data C u a) (a v).val = Flow.solve C (Flow.numbering u a) v := by
  rw [value,run,build_eq,size_data,length_data,get_arc,
    ← (Flow.solver_answer C (Flow.numbering u a)).2.1]
  simp only [Flow.restore,Flow.read,Flow.lift,Flow.unpack,node,edge,row,List.getElem?_map]
  cases (Flow.instanceOf C (Flow.numbering u a)).answerWords[
    (u (C.edge v).1).val * (m + l) + (m + (a v).val) + 1]? <;> simp

theorem value_time {Ω : Type*} {R : Type} [Code R] {e : Ω → R}
    {d : Ω → Input} {i : Ω → ℕ} (hd : Runs e d) (hi : Runs e i) :
    Runs e (fun x => value (d x) (i x)) := by
  have v := arc_time hd (hd.fst.plus hi)
  have n := hd.fst.plus hd.snd.count
  have k := ((v.fst.times n).plus (hd.fst.plus hi)).plus (.const 1)
  exact v.snd.snd.fst.add (((run_time hd).atIndex k).getD (.const 0))

end ATSP.Runtime.FlowTape
