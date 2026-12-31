/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnCircuit
public import ATSP.Runtime.FlowSolver
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.NodupEquivFin

/-! # From an open regional network to the ordered Hamiltonian path

Number both the true network vertices and the auxiliary vertices indexing
arc copies. The supplied regional decoder reads the resulting regional
flow. The return records and the final Euler traversal are constructed
here in the original vertex order.
-/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset Path Path.Rooted Prices Network Cslib.Algorithms.Lean.TSP
open ATSP.Prices.Compact (Point prices)

section ListSolver
variable {U E : Type*} [DecidableEq U] [DecidableEq E] [I : Fintype E]
    {us : List U} {es : List E}

def numbered {A : Type*} [DecidableEq A] {l : List A} (h : ∀ i, i ∈ l) :
    A ≃ Fin l.dedup.length :=
  (List.Nodup.getEquivOfForallMemList l.dedup (List.nodup_dedup _)
    (fun i => List.mem_dedup.mpr (h i))).symm

omit [DecidableEq E] in
theorem solution_cast (N : Circuit U E) {m : ℕ} (p : U ⊕ E ≃ Fin m) (J : Fintype E) :
    @Flow.solve U E J (cast (congrArg (fun t => @Circuit U E t) (Subsingleton.elim I J)) N)
      _ m p = @Flow.solve U E I N _ m p := by
  cases Subsingleton.elim I J
  rfl

end ListSolver

variable {V U E : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {vs : List V} {hx : PathFeasible s t x} {R : Finset V} {p : Point V}
    {c : DirectedMetric V} {π : V → ℚ}

theorem walk {y : Amount V} {seed : R → Finset V} (hr : Representatives x R)
    (hx : PathFeasible s t x) (h : Joined x y s t R seed) (full : ∀ i, i ∈ vs) :
    EulerWalk s t y (euler vs s y) := by
  apply euler_spec full h.integral h.boundary
  intro S ne h₁ h₂
  by_contra! hle
  have hi := le_antisymm hle (sum_nonneg fun _ _ => sum_nonneg fun _ _ => h.integral.nonneg _)
  have ho := boundary_div h.boundary S
  rw [hi,sub_zero,ite_eq_right h₁,ite_eq_right h₂,sub_zero] at ho
  have hc := Attachment.closed_of_no_entry h.integral.nonneg ho hi
  apply h₁
  refine join_closed hx h.boundary h.integral.nonneg h.support hc (fun i => ?_) ne
  obtain ⟨v,hv,hi'⟩ := hr.all i
  rw [component_eq hi']
  obtain ⟨hs,he⟩ := h.lift S hc ⟨v,hv⟩
  exact he.lift hs

def ends (vs : List V) (R : Finset V) := members vs R ×ˢ [false,true]

omit [Fintype V] in
theorem ends_full (full : ∀ i, i ∈ vs) (R : Finset V) (e : R × Bool) : e ∈ ends vs R :=
  List.mem_product.mpr ⟨members_full full R _,by cases e.2 <;> simp⟩

variable [DecidableEq U] [DecidableEq E] [Fintype E]
    {σ : ℚ} {us : List U} {es : List E}
    (C : Chain hx R) (P : ReturnPlan hx R) (T : Path.Table x (prices p {s,t}))
    (d : Metrics x) (G : RegionGraph U E hx σ)
    (hr : Representatives x R) (hl : 2 ≤ σ)
    (full : ∀ i, i ∈ vs) (nodes : ∀ i, i ∈ us) (arcs : ∀ i, i ∈ es)

def solution : E ⊕ Ticket C → ℚ :=
  let N := circuit C P T d G hr hl full
  let labels := either es (tickets vs C)
  let J : Fintype (E ⊕ Ticket C) :=
    ⟨labels.toFinset,fun i => List.mem_toFinset.mpr (either_full arcs (tickets_full full C) i)⟩
  let M := cast (congrArg (fun t => @Circuit (U ⊕ R × Bool) (E ⊕ Ticket C) t)
    (Subsingleton.elim (@instFintypeSum E (Ticket C) _ _) J)) N
  @Flow.solve _ _ J M _ _
    (numbered (either_full (either_full nodes (ends_full full R))
      (either_full arcs (tickets_full full C))))

theorem solution_spec [Fintype U] :
    Flow.Optimal (G.splice C P T d hr hl) (solution C P T d G hr hl full nodes arcs) := by
  unfold solution
  dsimp only
  rw [solution_cast,circuit_eq]
  exact Flow.solved _ _

variable (regional : (E → ℚ) → E → Record V)

def output :=
  let z := solution C P T d G hr hl full nodes arcs
  let y := decode C P vs (Sparse.edge p {s,t}) (crossings vs hx R)
    (either es (tickets vs C)) z (regional (z ∘ Sum.inl))
  shortcut s t (euler vs s y)

theorem output_spec [Fintype U] (H : System (terminals s t) (arcCost c) x (prices p {s,t}) π)
    (hd : Internal (prices p {s,t}) d)
    (good : ∀ z, G.Free z → Regional G P (prices p {s,t}) z (regional z)) {b : ℚ}
    (hc : ∑ i, G.cost i * G.mass i ≤ insideBill x (prices p {s,t}) σ + b) :
    let l := output C P T d G hr hl full nodes arcs regional
    Hamiltonian s t l ∧ walkCost c.cost s l t ≤
      σ * price (toll (prices p {s,t})) x + returns C T d P σ + b - (π t - π s) := by
  have hm := solution_spec C P T d G hr hl full nodes arcs
  obtain ⟨hy,hcost⟩ := decode_spec full (Sparse.edge_eq p {s,t}) (crossings_full full hx R)
    (either_full arcs (tickets_full full C))
    (good _ (RegionGraph.free hm.rounded)) hd H.nonneg hm.rounded
  obtain ⟨ham,le⟩ := (walk hr hx hy full).shortcut_spec c
  have hb := circuit_cost C P T d G hr hl full H.nonneg hc
  simp only [circuit_eq] at hb
  rw [terminal_tolls H hy.boundary hy.integral.nonneg hy.support] at le
  exact ⟨ham,le.trans (sub_le_sub (hcost.trans (hm.bound.trans hb)) le_rfl)⟩

end ATSP.Runtime.Return
