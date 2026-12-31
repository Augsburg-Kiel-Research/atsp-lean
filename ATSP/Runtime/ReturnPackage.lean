/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnBudget
public import ATSP.Runtime.OrderedTour
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Attaching an oriented package of local plans to real components

The representative is found from the initial vertex of the stored walk.
The marker price on the component then certifies ownership of the entire
deletion region. The same procedure covers either orientation.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset ATSP.Path ATSP.Path.Rooted Prices Network ATSP.Scaled Deletion
open ATSP.Prices.Compact (Point)

variable {V : Type} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {hx : PathFeasible s t x} {R : Finset V} {p : Point V}
    {P : ReturnPlan hx R} {μ b σ τ : ℚ} {vs : List V} {π : V → ℚ} {c : DirectedMetric V}
    {Y : Shore {s,t} → ℚ} {o : Bool} {n : ℕ}

def owner (full : ∀ i, i ∈ vs) (hr : Representatives x R) (u : V) : R :=
  pick (members_full full R) (fun v => decide (u ∈ region x v.val)) (by
    obtain ⟨v,hv,he⟩ := hr.all u
    exact ⟨⟨v,hv⟩,decide_eq_true (by rw [region_eq]; exact he)⟩)

theorem owner_spec (full : ∀ i, i ∈ vs) (hr : Representatives x R) (u : V) :
    u ∈ component x (owner full hr u).val := by
  rw [← region_eq]
  unfold owner
  exact of_decide_eq_true (pick_spec (test := fun v : R => decide (u ∈ region x v.val))
    (members_full full R) _)

theorem assigned (full : ∀ i, i ∈ vs) (hr : Representatives x R)
    {f : Fin n → Node (directed o hx) (Rooted.prices x R Y)}
    (F : Control f (seed P)) (hn : ∀ A, 0 ≤ Y A) (i : Fin n) :
    F.W i ⊆ embed (component x (owner full hr ((f i).i.getD t)).val) := by
  have hu := (f i).route.start
  cases he : (f i).i with
  | none =>
    rw [he] at hu
    exact (disjoint_left.mp (f i).block.disjoint hu
      (F.schedule.subset i (mem_insert_self _ _))).elim
  | some u =>
    rw [he] at hu
    let g := owner full hr u
    refine (F.owner i).2.2 _ (retained_mono _ (F.schedule.subset i)
      (marker_retained P hn g)) ?_
    refine fun j hj => (f i).block.uniform _ (marker_positive hn x g) ?_ _ hu _ hj
      (some_mem.mpr (owner_spec full hr u))
    exact fun hd => seed_marks P g (Disjoint.mono_right (F.schedule.subset i) hd)

variable {f : Fin n → Node (directed o hx) (Rooted.prices x R (Compact.prices p {s,t}))}
    {F : Control f (seed P)} {rates : Fin n → Local.Line} {pattern : Finset ℚ}
    {T : Path.Table x (Compact.prices p {s,t})} {full : ∀ i, i ∈ vs}

/-- Reorder only the pairing of the two gate distributions. All other
parts of the local plans, including their tariffs, are preserved. -/
def fromPackage (hr : Representatives x R)
    (H : System (terminals s t) (arcCost c) x (Compact.prices p {s,t}) π)
    (a : Ordered.Package F pattern σ τ rates) (hl : 2 ≤ σ)
    (hb : σ * coefficient full T R + (∑ i, Local.evalAt (rates i) pattern σ) ≤
      μ * coefficient full T R + b * unpaidTotal P (Compact.prices p {s,t})) :
    Paid full T P μ b := by
  let L := enlarged vs
  let all := enlarged_full full
  let D := ordered L all a.D
  let B : Adjusted P (Compact.prices p {s,t}) σ τ :=
    ⟨o,n,f,F,fun i => owner full hr ((f i).i.getD t),assigned full hr F H.nonneg,
      D,a.a,a.covers⟩
  refine ⟨σ,τ,B,hl,rfl,?_,?_⟩
  · intro M obs hM
    exact obs.uniform (Ordered.ordered_policy L all a.D a.policy) (directed_system hx H R o) hM
  · exact (add_le_add le_rfl (sum_le_sum fun i _ => a.bound i)).trans hb

end ATSP.Runtime.Return
