/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OrderedIndex
public import ATSP.Runtime.PlacementExecute
public import ATSP.Network.Compile
public import ATSP.Path.Reorient
public import ATSP.Scaled.Uniform

/-! # Computing the tour for a priced collection of local plans

The policy and the tariffs depend on the local plans alone. Their
guarantees therefore hold after installing the explicit common gate
order. A physical edge evaluator is supplied so the runtime can sum
over the compact price table.
-/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Ordered
open Scaled Deletion Network Finset Attachment Cslib.Algorithms.Lean.TSP

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {B S : Finset V} {Y : Prices.Shore B → ℚ} {σ τ : ℚ}
    {f : Fin n → Node x Y} {π : V → ℚ} {c : DirectedMetric V}

/-- Reverse the entire stored vertex sequence and drop its new head. -/
def mirror (p : Node x Y) : Node (Rank.rev x) Y where
  prior := p.prior
  zone := p.zone
  block := Local.reverse_block p.block
  i := p.j
  j := p.i
  l := (p.i :: p.l).reverse.tail
  route := by
    obtain ⟨l,h,eq,_⟩ := Path.Rooted.turn_route Y p.route
    rw [← eq]
    exact h

theorem mirror_spec (p : Node x Y) : Local.Mirror p (mirror p) := by
  obtain ⟨l,_,eq,cost⟩ := Path.Rooted.turn_route Y p.route
  have he : (mirror p).l = l := congrArg List.tail eq.symm
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · rw [he]
    exact eq
  · rw [Node.W,he]
    exact cost

/-- The output of a local plan constructor at one common pattern. -/
structure Package (F : Control f S) (P : Finset ℚ) (σ τ : ℚ) (rates : Fin n → Local.Line) where
  D : Ledger x (fun i => (f i).zone) σ τ
  a : Fin n → Tariff V
  policy : Policy F D (Local.low F P)
  covers : ∀ i, (a i).Covers (D.p i) (f i)
  bound : ∀ i, (a i).total (D.p i) σ ≤ Local.evalAt (rates i) P σ

abbrev Factory (F : Control f S) (rates : Fin n → Local.Line) :=
  ∀ {P σ τ}, Local.ValidPattern F P σ τ → Package F P σ τ rates

variable (vs : List V) (full : ∀ i, i ∈ vs)
    (D : Ledger x (fun i => (f i).zone) σ τ) (a : Fin n → Tariff V)
    {edge : V → V → ℚ} (he : edge = Path.toll Y)

theorem ordered_policy {F : Control f S} {H : Fin n → Prop} (hp : Policy F D H) :
    Policy F (ordered vs full D) H := ⟨hp.split,hp.high,hp.low⟩

include he in
theorem program_eq :
    (ordered vs full D).program edge a = (ordered vs full D).program (Path.toll Y) a :=
  congrArg (fun w => (ordered vs full D).program w a) he

/-- Solve, realize the tariffs by directed shortest paths, and add the seed. -/
def produce (r u : V) (l : List V) :=
  Placement.produce (D := ordered vs full D) (a := a) (program_eq vs full D a he)
    (index vs full D) (wires_full vs full D) vs edge r u l

def tour (r u : V) (l : List V) :=
  Placement.tour (D := ordered vs full D) (a := a) (program_eq vs full D a he)
    (index vs full D) (wires_full vs full D) vs edge r u l

/-- Reuse an already constructed circuit ledger by transporting the
indexing and wire list. The equality has no runtime content. -/
def givenTour {A : Ledger x (fun i => (f i).zone) σ τ}
    (h : A = ordered vs full D) (r u : V) (l : List V) : List V :=
  let hc : A.program edge a = A.program (Path.toll Y) a :=
    congrArg (fun w => A.program w a) he
  let idx : Placement.Vertex A ⊕ Placement.Arc A ≃ Fin (size vs full D) :=
    cast (congrArg (fun W => Placement.Vertex W ⊕ Placement.Arc W ≃ Fin (size vs full D))
      h.symm) (index vs full D)
  let es : List A.E := cast (congrArg (fun W => List W.E) h.symm) (wires vs full D)
  have hall : ∀ e, e ∈ es := by subst A; exact wires_full vs full D
  Placement.tour (D := A) (a := a) hc idx hall vs edge r u l

theorem givenTour_eq {A : Ledger x (fun i => (f i).zone) σ τ}
    (h : A = ordered vs full D) (r u : V) (l : List V) :
    givenTour vs full D a he h r u l = tour vs full D a he r u l := by
  subst A
  rfl

def fixedTour (h : D = ordered vs full D) (r u : V) (l : List V) :=
  givenTour vs full D a he h r u l

theorem fixedTour_eq (h : D = ordered vs full D) (r u : V) (l : List V) :
    fixedTour vs full D a he h r u l = tour vs full D a he r u l :=
  givenTour_eq vs full D a he h r u l

theorem tour_spec (r : V) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    {u : V} {l : List V} (hs : finish u l = u) (len : l.length ≤ 3 * Fintype.card V)
    {F : Control f S} (seed : S = (u :: l).toFinset)
    (hx : ∀ e, x e ≤ (Capacity.cap (Fintype.card V) : ℚ)) (hσ : σ ≤ 3)
    {H : Fin n → Prop} (hp : Policy F D H) (ht : ∀ i, (a i).Covers (D.p i) (f i)) :
    let q := produce vs full D a he r u l
    let ys := tour vs full D a he r u l
    Hamiltonian r r ys ∧
    walkCost c.cost r ys r ≤ charge c.cost u l +
      (σ * price c.cost x + ∑ i, (a i).total (D.p i) σ) ∧
    (euler vs r q).length ≤ tourBudget (Fintype.card V) ∧
    traceCalls vs (fuel q) r q ≤ 2 * tourBudget (Fintype.card V) + 1 := by
  subst S
  rw [← Portions.toll_price D.feasible sys]
  exact Placement.tour_spec (D := ordered vs full D) (a := a) (program_eq vs full D a he)
    (index vs full D) (wires_full vs full D) full r sys hs len F hx hσ
    (fun i => Expand.of_covers (ht i)) he
    (fun _ s h => s.uniform (ordered_policy vs full D hp) sys h)

section
variable {P : Finset ℚ} {rates : Fin n → Local.Line} {F : Control f S}
    (p : Package F P σ τ rates)

def Package.run (r u : V) (l : List V) := tour vs full p.D p.a he r u l

theorem Package.run_spec (r : V) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    {u : V} {l : List V} (hs : finish u l = u) (len : l.length ≤ 3 * Fintype.card V)
    (seed : S = (u :: l).toFinset)
    (hx : ∀ e, x e ≤ (Capacity.cap (Fintype.card V) : ℚ)) (hσ : σ ≤ 3) :
    let ys := p.run vs full he r u l
    Hamiltonian r r ys ∧ walkCost c.cost r ys r ≤ charge c.cost u l +
      (σ * price c.cost x + ∑ i, Local.evalAt (rates i) P σ) := by
  obtain ⟨ham,cost,_⟩ := tour_spec vs full p.D p.a he r sys hs len seed hx hσ p.policy p.covers
  exact ⟨ham,cost.trans (add_le_add le_rfl (add_le_add le_rfl
    (sum_le_sum fun i _ => p.bound i)))⟩

end
end ATSP.Runtime.Ordered
