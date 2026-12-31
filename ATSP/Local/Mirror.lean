/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Endpoint

/-! # Reversing all trials without changing any seed -/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path

variable {V : Type*} [DecidableEq V] [Fintype V] {B S : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {n : ℕ} {f : Fin n → Node x Y}
    {g : Fin n → Node (rev x) Y} {π : V → ℚ} {c : DirectedMetric V}

structure Mirror (p : Node x Y) (q : Node (rev x) Y) : Prop where
  prior : q.prior = p.prior
  zone : q.zone = p.zone
  start : q.i = p.j
  stop : q.j = p.i
  trail : q.i :: q.l = (p.i :: p.l).reverse
  toll : q.W = p.W

theorem mirror_node (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (p : Node x Y) :
    ∃ q, Mirror p q := by
  obtain ⟨l,hl,eq,cost⟩ := reverse_cost (x := rev x) (localPrice Y p.prior p.zone 1) p.route
  rw [restrict_fare (reverse_block p.block) (reverse_system h hx) hl,
    restrict_fare p.block h p.route,div_one,div_one] at cost
  exact ⟨⟨_,_,reverse_block p.block,_,_,_,hl⟩,rfl,rfl,rfl,rfl,eq,cost⟩

theorem mirror_schedule (h : Schedule x Y S f) (g : Fin n → Node (rev x) Y)
    (m : ∀ i, Mirror (f i) (g i)) : Schedule (rev x) Y S g := by
  induction h with
  | done => exact .done _
  | @step n p f tail ih =>
    let q := g 0
    have eq : Mirror p q := by simpa only [Fin.cons_zero] using m 0
    have nxt : q.next = p.next := by simp only [Node.next,eq.prior,eq.trail,List.toFinset_reverse]
    have ih' := ih (fun i => g i.succ) (fun i => by simpa only [Fin.cons_succ] using m i.succ)
    rw [← nxt] at ih'
    have r := Schedule.step q ih'
    rw [← eq.prior]
    have he : (Fin.cons q (fun i : Fin n => g i.succ) : Fin (n+1) → Node (rev x) Y) = g := by
      funext i
      cases i using Fin.cases <;> simp [q]
    rw [he] at r
    exact r

def reverseControl (F : Control f S) (m : ∀ i, Mirror (f i) (g i)) : Control g S where
  schedule := mirror_schedule F.schedule g m
  nonempty := F.nonempty
  feasible := rev_feasible F.feasible
  W := F.W
  owner i := by rw [(m i).prior,(m i).zone]; exact F.owner i
  φ D := opposite x (F.φ D)
  split D := by
    have eq : ActiveSet g D = ActiveSet f D := by
      classical
      ext v
      simp only [ActiveSet,mem_filter,fun i => (m i).prior,fun i => (m i).zone]
    rw [eq]
    exact (F.split D).reversed F.feasible

theorem rev_above (F : Control f S) (m : ∀ i, Mirror (f i) (g i)) (i j) :
    (reverseControl F m).Above i j ↔ F.Above i j := by
  simp only [Control.Above,reverseControl,(m i).zone,(m j).zone]

theorem rev_lower (F : Control f S) (m : ∀ i, Mirror (f i) (g i)) (i) :
    (reverseControl F m).lower i = opposite x (F.lower i) := rfl

theorem rev_clear (F : Control f S) (m : ∀ i, Mirror (f i) (g i)) (i) :
    Clear (reverseControl F m) i ↔ Clear F i := by
  unfold Clear
  refine forall_congr' fun j => ?_
  rw [rev_above,rev_lower,(m j).zone]
  apply imp_congr_right
  intro _
  change (1/2 ≤ outgoing (opposite x (F.lower j)) (f j).zone ∧
    1/2 ≤ outgoing (opposite (rev x) (opposite x (F.lower j))) (f j).zone) ↔ _
  rw [opposite_twice]
  exact and_comm

end ATSP.Local
