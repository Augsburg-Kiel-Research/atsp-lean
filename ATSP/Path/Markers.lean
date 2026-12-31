/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.TollMetric
public import ATSP.Path.Joining
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Retaining whole support components in the deletion order

Subdivide the single closing incidence. Give each whole real component
a bookkeeping price of one. Its seed already meets it, so it contributes
nothing to unpaid coverage. No walk internal to a component pays this price.
This permits use of the tour deletion lemmas without changing their rules.
-/

@[expose] public section
namespace ATSP.Path.Rooted
open Finset Prices Rank

variable {V : Type*} [DecidableEq V] {i : V} {S T : Finset V}

abbrev Region (V : Type*) [DecidableEq V] := Shore ({none} : Finset (Option V))

def embed (S : Finset V) := S.image some

@[simp] theorem some_mem : some i ∈ embed S ↔ i ∈ S := by simp [embed]

@[simp] theorem none_out : none ∉ embed S := by simp [embed]

theorem embed_mono (h : S ⊆ T) : embed S ⊆ embed T := image_mono some h

theorem embed_disjoint (h : Disjoint S T) : Disjoint (embed S) (embed T) := by
  apply disjoint_left.mpr
  rintro (_|a) ha hb
  · exact none_out ha
  · exact disjoint_left.mp h (some_mem.mp ha) (some_mem.mp hb)

def mark (S : Finset V) (hs : S.Nonempty) : Region V :=
  ⟨embed S,hs.image _,disjoint_singleton_right.mpr none_out⟩

variable [Fintype V] {s t : V} {x : Amount V} {R : Finset V}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}

theorem incoming_embed (s t : V) (x : Amount V) (S : Finset V) :
    incoming (subdivide s t x) (embed S) = incoming x S + (if s ∈ S then 1 else 0) := by
  rw [incoming_subdivide _ _ _ _ none_out,show pre some (embed S) = S by ext; simp [pre]]

omit [Fintype V] in
theorem strong_embed (hs : Strong x S) : Strong (subdivide s t x) (embed S) := by
  rintro (_|i) hi (_|j) hj
  · exact .refl
  · exact (none_out hi).elim
  · exact (none_out hj).elim
  have hr := hs i (some_mem.mp hi) j (some_mem.mp hj)
  clear hj
  induction hr with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨some_mem.mpr h.1,some_mem.mpr h.2.1,h.2.2⟩

abbrev Index (s t : V) (R : Finset V) := Shore {s,t} ⊕ R

noncomputable def zone (x : Amount V) : Index s t R → Finset V :=
  Sum.elim Subtype.val fun v => component x v.val

noncomputable def tag (x : Amount V) : Index s t R → Region V :=
  Sum.elim (fun A => mark A.val A.property.1)
    (fun v => mark (component x v.val) ⟨v.val,self_component x v.val⟩)

theorem tag_val (x : Amount V) (a : Index s t R) :
    (tag x a).val = embed (zone x a) := by cases a <;> rfl

def weight (Y : Shore {s,t} → ℚ) : Index s t R → ℚ := Sum.elim Y (fun _ => 1)

noncomputable def prices (x : Amount V) (R : Finset V) (Y : Shore {s,t} → ℚ) (A : Region V) :=
  ∑ a : Index s t R, if tag x a = A then weight Y a else 0

theorem dot (x : Amount V) (R : Finset V) (Y : Shore {s,t} → ℚ) (f : Region V → ℚ) :
    (∑ A, prices x R Y A * f A) =
      (∑ A, Y A * f (mark A.val A.property.1)) +
      ∑ v : R, f (mark (component x v.val) ⟨v.val,self_component x v.val⟩) := by
  unfold prices
  simp only [sum_mul]
  rw [sum_comm]
  have hh (a : Index s t R) :
      ∑ A, (if tag x a = A then weight Y a else 0) * f A = weight Y a * f (tag x a) := by
    rw [sum_eq_single_of_mem (tag x a) (mem_univ _) ?_,ite_eq_left rfl]
    intro i _ hi
    rw [ite_eq_right hi.symm,zero_mul]
  refine (sum_congr rfl fun a _ => hh a).trans ?_
  simp only [Fintype.sum_sum_type,weight,tag,Sum.elim_inl,Sum.elim_inr,one_mul]

theorem nonneg (hn : ∀ A, 0 ≤ Y A) (x : Amount V) (R : Finset V) (A : Region V) :
    0 ≤ prices x R Y A := by
  refine sum_nonneg fun a _ => ?_
  split
  · cases a with
    | inl a => exact hn _
    | inr v => exact zero_le_one
  · exact le_rfl

theorem supported {A : Region V} (hp : 0 < prices x R Y A) :
    ∃ a : Index s t R, 0 < weight Y a ∧ tag x a = A := by
  by_contra! h
  refine hp.not_ge (sum_nonpos fun a _ => ?_)
  split
  · next he => exact le_of_not_gt fun h' => h a h' he
  · exact le_rfl

theorem marker_positive (hn : ∀ A, 0 ≤ Y A) (x : Amount V) (v : R) :
    0 < prices x R Y (mark (component x v.val) ⟨v.val,self_component x v.val⟩) := by
  let A := mark (component x v.val) ⟨v.val,self_component x v.val⟩
  let f (a : Index s t R) := if tag x a = A then weight Y a else 0
  have hf (a) : 0 ≤ f a := by
    unfold f
    split
    · cases a with
      | inl a => exact hn _
      | inr v => exact zero_le_one
    · exact le_rfl
  have one : f (.inr v) = 1 := by rw [show f (.inr v) = _ from ite_eq_left rfl]; rfl
  exact (show 0 < f (.inr v) from one.symm ▸ zero_lt_one).trans_le
    (single_le_sum (f := f) (fun a _ => hf a) (mem_univ _))

private theorem original_component (H : System (terminals s t) (arcCost c) x Y π)
    {A} (hp : 0 < Y A) (v : V) :
    Disjoint A.val (component x v) ∨ A.val ⊆ component x v := by
  by_cases h : Disjoint A.val (component x v)
  · exact .inl h
  obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp h
  exact .inr (shore_inside H hp hi hi')

theorem laminar (H : System (terminals s t) (arcCost c) x Y π) (a b : Index s t R)
    (ha : 0 < weight Y a) (hb : 0 < weight Y b) :
    Disjoint (zone x a) (zone x b) ∨ zone x a ⊆ zone x b ∨ zone x b ⊆ zone x a := by
  rcases a with a|i <;> rcases b with b|j
  · exact H.laminar _ _ ha hb
  · exact (original_component H ha j.val).imp_right Or.inl
  · exact (original_component H hb i.val).imp (fun h => h.symm) Or.inr
  · by_cases hd : Disjoint (component x i.val) (component x j.val)
    · exact .inl hd
    obtain ⟨u,hu,hu'⟩ := not_disjoint_iff.mp hd
    exact .inr (.inl ((component_eq hu).symm.trans (component_eq hu')).subset)

theorem system (hx : PathFeasible s t x) (H : System (terminals s t) (arcCost c) x Y π)
    (R : Finset V) :
    System 0 (arcCost (tollMetric (prices x R Y) (nonneg H.nonneg x R)))
      (subdivide s t x) (prices x R Y) (halfPrice (prices x R Y)) := by
  refine toll_system (subdivide_feasible hx) _ ?_ ?_ ?_
  · intro A ha
    obtain ⟨a,hp,rfl⟩ := supported ha
    rw [tag_val,incoming_embed]
    rcases a with a|v
    · have h : s ∉ a.val := fun h => disjoint_left.mp a.property.2 h (by simp)
      rw [zone,Sum.elim_inl,ite_eq_right h,add_zero]
      exact H.tight _ hp
    · exact entry_mass hx v.val
  · intro A B ha hb
    obtain ⟨a,hp,rfl⟩ := supported ha
    obtain ⟨b,hq,rfl⟩ := supported hb
    rw [tag_val,tag_val]
    exact (laminar H a b hp hq).imp embed_disjoint (Or.imp embed_mono embed_mono)
  · intro A ha
    obtain ⟨a,hp,rfl⟩ := supported ha
    rw [tag_val]
    apply strong_embed
    rcases a with a|i
    · exact H.strong _ hp
    · exact strong_component _ _

end ATSP.Path.Rooted
