/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PlacementTour

/-! # Executing a supplied circuit with an explicit wire order

The ledger's type of wires refers to a strip partition. The executable
operations below read just the given circuit and the complete wire list.
An equality of finite instances lets us use this list in every finite sum.
-/

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.Placement
open Scaled Deletion Network Finset Attachment Cslib.Algorithms.Lean.TSP

universe u

private theorem solution_cast {U E : Type*} [DecidableEq U] [I : Fintype E] {m : ℕ}
    (C : Circuit U E) (p : U ⊕ E ≃ Fin m) (J : Fintype E) :
    @Flow.solve U E J (cast (congrArg (fun t => @Circuit U E t) (Subsingleton.elim I J)) C)
      _ m p = @Flow.solve U E I C _ m p := by
  cases Subsingleton.elim I J
  rfl

variable {V : Type u} [DecidableEq V] [Fintype V] {n m : ℕ} {x : Amount V}
    {B : Finset V} {Y : Prices.Shore B → ℚ} {σ τ : ℚ}
    {f : Fin n → Node x Y} {D : Ledger x (fun i => (f i).zone) σ τ}
    {a : Fin n → Tariff V} {π : V → ℚ} {c : DirectedMetric V}
    {vs : List V} {es : List D.E} {C : Circuit (Vertex D) (Arc D)} {z : Arc D → ℚ}

@[instance_reducible] def enumeration (full : ∀ e, e ∈ es) : Fintype (Arc D) :=
  letI : Fintype D.E := ⟨es.toFinset,fun e => List.mem_toFinset.mpr (full e)⟩
  inferInstance

def solution (C : Circuit (Vertex D) (Arc D)) (idx : Vertex D ⊕ Arc D ≃ Fin m)
    (full : ∀ e, e ∈ es) : Arc D → ℚ :=
  @Flow.solve (Vertex D) (Arc D) (enumeration full)
    (cast (congrArg (fun t => @Circuit (Vertex D) (Arc D) t)
      (Subsingleton.elim (inferInstance : Fintype (Arc D)) (enumeration full))) C)
    _ m idx

theorem solution_eq (idx : Vertex D ⊕ Arc D ≃ Fin m) (full : ∀ e, e ∈ es) :
    solution C idx full = Flow.solve C idx := solution_cast C idx _

theorem solution_spec (idx : Vertex D ⊕ Arc D ≃ Fin m) (full : ∀ e, e ∈ es) :
    Flow.Optimal C (solution C idx full) := by
  rw [solution_eq]
  exact Flow.solved C idx

def site (p : D.Placement z) : Vertex D → V :=
  Sum.elim (Sum.elim id fun e => right D (e.1,e.2.castSucc))
    fun k => if k.2 then p.stop k.1 else p.start k.1

def walks (D : Ledger x (fun i => (f i).zone) σ τ) (gates : Key V n → List V) :
    Arc D → List V :=
  Sum.elim (fun e => if e.2 = Layout.center n then [e.1.1.2] else []) gates

def expand (full : ∀ e, e ∈ es) (C : Circuit (Vertex D) (Arc D)) (z : Arc D → ℚ)
    (p : D.Placement z) (gates : Key V n → List V) : Amount V :=
  let edge := C.edge
  letI : Fintype (Arc D) := enumeration full
  fun a => ∑ e, z e * visits (site p (edge e).1) (walks D gates e) a

theorem expand_eq (full : ∀ e, e ∈ es) {p : D.Placement z} (w : Rendering p a) :
    expand full C z p w.gates = C.result z (Rendering.site p) w.walks := by
  have he := Subsingleton.elim (enumeration full) (inferInstance : Fintype (Arc D))
  unfold expand
  rw [he]
  rfl

/-- Solve, scan, and expand. The previously selected seed is added once. -/
def realized (hc : C = D.program (Path.toll Y) a) (idx : Vertex D ⊕ Arc D ≃ Fin m)
    (full : ∀ e, e ∈ es) (r u : V) (l : List V) (gates : Key V n → List V) : Amount V :=
  let z := solution C idx full
  let p := place hc (solution_spec (C := C) idx full).rounded r full
  visits u l + expand full C z p gates

def run (hc : C = D.program (Path.toll Y) a) (idx : Vertex D ⊕ Arc D ≃ Fin m)
    (full : ∀ e, e ∈ es) (vs : List V) (r u : V) (l : List V) (gates : Key V n → List V) :=
  shortcut r r (euler vs r (realized hc idx full r u l gates))

theorem realized_eq (hc : C = D.program (Path.toll Y) a) (idx : Vertex D ⊕ Arc D ≃ Fin m)
    (full : ∀ e, e ∈ es) (r u : V) (l : List V)
    (w : Rendering (place hc (solution_spec (C := C) idx full).rounded r full) a) :
    realized hc idx full r u l w.gates =
      visits u l + C.result (solution C idx full)
        (Rendering.site (place hc (solution_spec (C := C) idx full).rounded r full)) w.walks :=
  congrArg (visits u l + ·) (expand_eq full w)

/-- Any supplied valid gate walks yield a tour with the same cost guarantee. -/
theorem run_spec (hc : C = D.program (Path.toll Y) a) (idx : Vertex D ⊕ Arc D ≃ Fin m)
    (full : ∀ e, e ∈ es) (hv : ∀ i, i ∈ vs) (r : V)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    {u : V} {l : List V} (hs : finish u l = u) (F : Control f (u :: l).toFinset)
    (hl : ∀ M, Observation F D M → Uniform M (u :: l).toFinset → Uniform M univ)
    (w : Rendering (place hc (solution_spec (C := C) idx full).rounded r full) a) :
    let ys := run hc idx full vs r u l w.gates
    Hamiltonian r r ys ∧
      walkCost c.cost r ys r ≤ charge c.cost u l +
        (σ * price (Path.toll Y) x + ∑ i, (a i).total (D.p i) σ) := by
  subst C
  have hz := solution_spec (C := D.program (Path.toll Y) a) idx full
  obtain ⟨he,hcost⟩ := seeded_walk hv r sys hs hz.rounded
    (w.supported hz.rounded) (w.bill hz.rounded)
    (fun M hm he => hl M (w.observe F hz.rounded he) hm)
  dsimp only [run]
  rw [realized_eq]
  exact ⟨(he.shortcut_spec c).1,(he.shortcut_spec c).2.trans
    (hcost.trans (add_le_add le_rfl (hz.bound.trans_eq (D.cost _ _))))⟩

/-- The tariff obligations supply walks that additionally meet the
length and traversal budgets. -/
theorem attainable (hc : C = D.program (Path.toll Y) a) (idx : Vertex D ⊕ Arc D ≃ Fin m)
    (full : ∀ e, e ∈ es) (hv : ∀ i, i ∈ vs) (r : V)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    {u : V} {l : List V} (hs : finish u l = u) (len : l.length ≤ 3 * Fintype.card V)
    (F : Control f (u :: l).toFinset)
    (hx : ∀ e, x e ≤ (Capacity.cap (Fintype.card V) : ℚ)) (hσ : σ ≤ 3)
    (ht : ∀ i, (a i).Covers (D.p i) (f i))
    (hl : ∀ M, Observation F D M → Uniform M (u :: l).toFinset → Uniform M univ) :
    ∃ gates : Key V n → List V,
      let q := realized hc idx full r u l gates
      let ys := run hc idx full vs r u l gates
      Hamiltonian r r ys ∧
      walkCost c.cost r ys r ≤ charge c.cost u l +
        (σ * price (Path.toll Y) x + ∑ i, (a i).total (D.p i) σ) ∧
      (euler vs r q).length ≤ tourBudget (Fintype.card V) ∧
      traceCalls vs (fuel q) r q ≤ 2 * tourBudget (Fintype.card V) + 1 := by
  subst C
  have hz := solution_spec (C := D.program (Path.toll Y) a) idx full
  obtain ⟨w,hw⟩ := traversal hv r sys hs len F hx hσ ht hl hz.rounded hz.bound
    (place (D := D) (a := a) (d := Path.toll Y) rfl hz.rounded r full)
  refine ⟨w.gates,?_⟩
  dsimp only [run]
  rw [realized_eq]
  exact hw

end ATSP.Runtime.Placement
