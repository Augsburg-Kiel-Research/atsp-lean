/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Control
public import ATSP.Local.Repair
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The reverse traversal of a fixed deletion schedule

The rules choosing paid inputs are applied afresh in the reversed
orientation. The visited sets, regions, walks and diameters are shared.
-/

@[expose] public section
namespace ATSP.Path.Rooted
open Finset Prices Deletion Rank Network

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
variable {x : Amount V} {Y : Shore B → ℚ} {n : ℕ} {f : Fin n → Node x Y}

omit [DecidableEq V] [Fintype V] in
theorem turn_cell (h : Cell x Y S T) : Cell (rev x) Y S T :=
  ⟨h.disjoint,Local.reversed_strong h.strong,h.uniform⟩

omit [DecidableEq V] [Fintype V] in
theorem turn_block (h : Deletion.Block x Y S T) : Deletion.Block (rev x) Y S T :=
  ⟨turn_cell h.toCell,h.inhabited,fun _ hu => h.maximal _ (turn_cell hu)⟩

theorem turn_route (Y : Shore B → ℚ) {i j : V} {l : List V} (h : Route x T i j l) :
    ∃ m, Route (rev x) T j i m ∧ j :: m = (i :: l).reverse ∧
      charge (toll Y) j m = charge (toll Y) i l := by
  induction l generalizing i with
  | nil =>
    have e : i = j := h.walk.2
    subst j
    exact ⟨[],⟨⟨List.isChain_singleton _,rfl⟩,by simp [h.start]⟩,rfl,rfl⟩
  | cons a l ih =>
    obtain ⟨m,hm,eq,hcost⟩ := ih h.tail
    have link : Route (rev x) T a i [i] :=
      ⟨⟨List.isChain_cons_cons.mpr ⟨h.walk.1.rel,List.isChain_singleton _⟩,rfl⟩,
        by simp [h.start,h.tail.start]⟩
    refine ⟨_,hm.append link,?_,?_⟩
    · simp only [← List.cons_append,eq,List.reverse_cons]
    · rw [hm.walk.charge_append,Network.charge,Network.charge,Network.charge,hcost,
        toll_symmetric Y a i,add_zero,add_comm]

theorem turn_diameter {i j : V} {L : ℚ} (h : Diameter x Y T i j L) :
    Diameter (rev x) Y T j i L := by
  constructor
  · intro a ha b hb
    obtain ⟨l,hl,hw⟩ := h.bounded b hb a ha
    obtain ⟨m,hm,_,he⟩ := turn_route Y hl
    exact ⟨m,hm,he.trans_le hw⟩
  · intro l hl
    obtain ⟨m,hm,_,he⟩ := turn_route Y hl
    exact (h.attained m hm).trans_eq he

noncomputable def turn (p : Node x Y) : Node (rev x) Y :=
  ⟨p.prior,p.zone,turn_block p.block,p.j,p.i,(turn_route Y p.route).choose,
    (turn_route Y p.route).choose_spec.1⟩

theorem turn_next (p : Node x Y) : (turn p).next = p.next := by
  unfold Node.next turn
  simp only [(turn_route Y p.route).choose_spec.2.1,List.toFinset_reverse]

theorem turn_price (p : Node x Y) : (turn p).W = p.W :=
  (turn_route Y p.route).choose_spec.2.2

theorem turn_schedule (hf : Schedule x Y S f) : Schedule (rev x) Y S (turn ∘ f) := by
  induction hf with
  | done => exact .done _
  | @step n p f _ ih =>
    have he : turn ∘ Fin.cons p f = Fin.cons (turn p) (turn ∘ f) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [he]
    exact .step _ (turn_next p ▸ ih)

noncomputable def opposite (F : Control f S) : Control (turn ∘ f) S :=
  ⟨turn_schedule F.schedule,F.nonempty,rev_feasible F.feasible,F.W,F.owner,
   fun W => rev (x - F.φ W),fun W => (F.split W).reversed F.feasible⟩

theorem both (F : Control f S) (i : Fin n) : 1 ≤ F.e i + (opposite F).e i :=
  (F.split (F.W i)).exit_sum F.feasible (active_subset (F.owner i))
    (f i).block.inhabited (F.proper i)

theorem paid_le (F : Control f S) (i : Fin n) : F.paidInput i ≤ F.e i := by
  have h := F.mass i
  unfold Control.paidInput
  split
  · exact h.2
  · exact h.1.trans h.2

noncomputable def expense (F : Control f S) (L : Fin n → ℚ) :=
  ∑ i, cap (f i).W (L i) (F.paidInput i) (F.e i)

theorem expense_pair (F : Control f S) (hy : ∀ R, 0 ≤ Y R)
    (ho : ∀ i, (f i).Ordinary)
    {L : Fin n → ℚ} (hd : ∀ i, Diameter x Y (f i).zone (f i).i (f i).j (L i)) :
    expense F L + expense (opposite F) L ≤ 8 * ∑ i, (f i).A := by
  rw [expense,expense,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Function.comp_apply,turn_price]
  obtain ⟨l,_,hl⟩ := (hd i).bounded _ (f i).route.start _ (f i).route.stop
  exact cap_pair ((charge_nonneg (toll_nonneg hy) _ l).trans hl)
    ((hd i).attained _ (f i).route) (ho i).tollBound
    (paid_le F i) (paid_le (opposite F) i) (both F i)

end ATSP.Path.Rooted
