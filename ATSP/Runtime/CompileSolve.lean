/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompileList
public import ATSP.Runtime.CompileTime

/-! # Solving the circuit from the vertex list and local plans

Use the list of all compiled row labels for every sum over circuit
arcs. The solver's ordinal indices use the same cuts and gate order.
The matrix producer and decoder take no ambient finite instances.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.Compile
open Scaled Network Prices.Compact
open ATSP.Runtime.Compact (Bits)
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow Cslib.Encoding Cslib.WordRAM

section
variable {U E : Type*} [DecidableEq U] [I : Fintype E]
    {l : ℕ} (C : Circuit U E) (idx : U ⊕ E ≃ Fin l)

def withArcs (J : Fintype E) :=
  @Flow.instanceOf U E J
    (cast (congrArg (fun t => @Circuit U E t) (Subsingleton.elim I J)) C) _ l idx

theorem withArcs_eq (J : Fintype E) :
    letI := I
    withArcs C idx J = Flow.instanceOf C idx := by
  cases Subsingleton.elim I J
  rfl

variable [DecidableEq E]

def listed {es : List E} (full : ∀ e, e ∈ es) :=
  withArcs C idx ⟨es.toFinset,fun e => List.mem_toFinset.mpr (full e)⟩

theorem listed_eq {es : List E} (full : ∀ e, e ∈ es) :
    listed C idx full = Flow.instanceOf C idx := withArcs_eq C idx _

end

namespace Input
universe u
variable {V : Type u} [DecidableEq V] {n k h d m : ℕ}
    {vs : List V} {full : ∀ i, i ∈ vs} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ} (I : Input vs full x T σ τ)
    (p : Point V) (B : Finset V) (a : Fin n → Tariff V)

def compiled :=
  letI := vertices vs full
  listed (I.build p B a) (Ordered.index vs full I.ledger) (labels_full vs full I.ledger)

theorem compiled_eq :
    letI := vertices vs full
    I.compiled p B a = matrix vs full I.ledger B p a := by
  let := vertices vs full
  exact listed_eq (I.build p B a) (Ordered.index vs full I.ledger) (labels_full vs full I.ledger)

def solve :=
  letI := vertices vs full
  Flow.restore (I.build p B a) (Ordered.index vs full I.ledger) (I.compiled p B a).answerWords

theorem solve_eq :
    letI := vertices vs full
    I.solve p B a = Flow.solve (I.build p B a) (Ordered.index vs full I.ledger) := by
  let := vertices vs full
  unfold solve
  rw [compiled_eq]
  exact (Flow.solver_answer (I.build p B a) (Ordered.index vs full I.ledger)).2.1

theorem solve_spec :
    letI := vertices vs full
    let C := I.ledger.program (Path.toll (prices p B)) a
    let z := I.solve p B a
    Flow.Optimal C z ∧
      C.bill z ≤ σ * price (Path.toll (prices p B)) x + ∑ i, (a i).total (I.plans i) σ := by
  let := vertices vs full
  have hh : Flow.Optimal (I.build p B a) (I.solve p B a) := by
    rw [solve_eq]
    exact Flow.solved _ _
  rw [build_eq] at hh
  exact ⟨hh,hh.bound.trans_eq (I.ledger.cost _ _)⟩

variable {p a}

theorem execute (hn : n ≤ vs.dedup.length) (hx : ∀ e, x e ≤ (m : ℚ)) (hs : σ ≤ (k : ℚ))
    (hp : ∀ t v, Bits (p.height t v) d) (ha : TariffBits a h) :
    let v := vs.dedup.length
    let J := I.compiled p B a
    (encCostFlowInstance J).length ≤ inputBound v m k d h ∧
      ∃ b ≤ wordWidth v m k d h, ∃ t ≤ instructions v m k d h,
        ExecutesList b program (.init J.encode) J.answerWords t ∧
        (encList encNat J.answerWords).length ≤ outputBound v m k d h := by
  let := vertices vs full
  have he : vs.dedup.length = Fintype.card V :=
    Strips.count (fun i => List.mem_dedup.mpr (full i)) (List.nodup_dedup vs)
  rw [he] at hn ⊢
  rw [compiled_eq]
  obtain ⟨b,hb,t,ht,hr,ho,_⟩ := executes vs full I.ledger B hn hx hs hp ha
  exact ⟨input_length vs full I.ledger B hn hx hs hp ha,b,hb,t,ht,hr,ho⟩

end Input
end ATSP.Runtime.Compile
