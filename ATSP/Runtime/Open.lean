/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Owner
public import ATSP.Runtime.SplitLP
public import ATSP.Local.Choices

/-! # State carried between deletion steps

Freeze the split the first time a region opens. Record both high
tests for the current zone, so a descendant need not recompute the
decision at any earlier node.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.Process
open Finset Prices Deletion Rank Local Reach
variable {V : Type} [DecidableEq V] [Fintype V] [BoxLP.Order V] {B S T : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {A : Finset (Finset V)}
    {π : V → ℚ} {c : DirectedMetric V} {solver : Optimize.Solver}

abbrev Flow (V : Type) := Finset V → Amount V
abbrev Flags (V : Type) := Finset V → Finset V → Bool
abbrev Walk (V : Type) := V × V × List V
abbrev Picker (V : Type) := Finset V → Finset V → Amount V → Bool → Walk V

def extend (solver : Optimize.Solver) (x : Amount V) (A : Finset (Finset V))
    (S T : Finset V) (φ : Flow V) : Flow V :=
  fun W => if W ∈ opened A S then φ W else SplitLP.atVisit solver x T W

theorem extend_spec (ha : Active A Y) (correct : Optimize.Correct solver)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (hs : S ⊆ T)
    {φ : Flow V} (hr : Ready x Y S φ) :
    Ready x Y T (extend solver x A S T φ) ∧
      ∀ W ∈ retained Y S, extend solver x A S T φ W = φ W := by
  unfold extend
  rw [opened_eq ha]
  refine ⟨?_,fun W hw => ite_eq_left hw⟩
  intro W hw
  dsimp only
  split
  next h' =>
    have sp := hr W h'
    exact ⟨sp.nonneg,sp.le,sp.increasing,sp.decreasing,fun i hi =>
      sp.divergence i (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun v => (mem_sdiff.mp hi).2 (hs v)⟩)⟩
  next => exact SplitLP.ready correct hx h T W hw

def mark (x q : Amount V) (W T : Finset V) (ok : Flags V) : Flags V :=
  let high := decide (1/2 ≤ outgoing q T ∧ 1/2 ≤ outgoing (rev (x-q)) T)
  fun D U => ok D U && (if W = D ∧ U ⊆ T then high else true)

omit [BoxLP.Order V] in
theorem mark_iff (x q : Amount V) (W T : Finset V) (ok : Flags V) (D U : Finset V) :
    mark x q W T ok D U = true ↔ ok D U = true ∧ (W = D → U ⊆ T → High x q T) := by
  by_cases a : W = D <;> by_cases b : U ⊆ T <;> simp [mark,a,b,High]

structure Record (V : Type) where
  prior : Finset V
  zone : Finset V
  region : Finset V
  lower : Amount V
  path : Walk V

def Meets (x : Amount V) (Y : Shore B → ℚ)
    (P : Node x Y → Amount V → Prop → Prop) (pick : Picker V) : Prop :=
  ∀ (S T : Finset V) (ht : Block x Y S T), T ≠ univ →
    ∀ (W : Finset V) (φ : Amount V), Split (level W) (W \ S) x φ → T ⊆ W \ S →
      ∀ b : Bool, ∃ i j l, pick S T φ b = (i,j,l) ∧
        ∃ r : ATSP.Path.Route x T i j l, P ⟨S,T,ht,i,j,l,r⟩ φ (b = true)

def execute (solver : Optimize.Solver) (L : List V) (x : Amount V)
    (A : Finset (Finset V)) (pick : Picker V) :
    ℕ → Finset V → Flow V → Flags V → List (Record V)
  | 0, _, _, _ => []
  | k+1, S, φ, ok =>
    if S = univ then [] else
    match locate L x A S with
    | none => []
    | some (T,W) =>
      let q := φ W
      let w := pick S T q (ok W T)
      let U := S ∪ (w.1 :: w.2.2).toFinset
      ⟨S,T,W,q,w⟩ :: execute solver L x A pick k U
        (extend solver x A S U φ) (mark x q W T ok)

def run (solver : Optimize.Solver) (L : List V) (x : Amount V)
    (A : Finset (Finset V)) (pick : Picker V) (S : Finset V) :=
  execute solver L x A pick (Fintype.card V) S
    (SplitLP.atVisit solver x S) (fun _ _ => true)

variable {n : ℕ} {f : Fin n → Node x Y}

def records (F : Control f S) : List (Record V) :=
  List.ofFn fun i => ⟨(f i).prior,(f i).zone,F.W i,F.lower i,((f i).i,(f i).j,(f i).l)⟩

omit [BoxLP.Order V] in
theorem records_prepend {p : Node x Y} {W : Finset V} (hs : p.prior.Nonempty)
    (ho : Owner Y p.prior p.zone W) (F : Control f p.next) (hr : Ready x Y p.prior F.φ) :
    records (History.prepend hs ho F hr) =
      ⟨p.prior,p.zone,W,F.φ W,(p.i,p.j,p.l)⟩ :: records F := by
  rw [records,List.ofFn_succ]
  rfl

end ATSP.Runtime.Process
