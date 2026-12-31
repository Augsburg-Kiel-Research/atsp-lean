/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Barrier
public import ATSP.Network.Depth

/-! # Tracing an integral circulation on both ends of a label -/

@[expose] public section
namespace ATSP.Deletion
open Finset Network Network.Portions Network.Stages
variable {V : Type*} [DecidableEq V] [Fintype V] {B S W M : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n}


structure Trace (F : Control f S) (M : Finset V) where
  p : ∀ i, Allocation x (f i).zone (F.paidInput i) (F.e i)
  rules : ∀ i, F.Rules i (p i)
  L : Fin n → ℚ
  diam : ∀ i, Diameter x Y (f i).zone (f i).i (f i).j (L i)
  z : Link (Layout.Labels p) (n+n) ⊕ Gate n → ℚ
  round : ((Layout.route p F.feasible).network.circuit (Layout.route p F.feasible).wires.price
    (gateCost f L)).Rounding z
  joined : Gates.Joined ((Layout.route p F.feasible).wires.geometry diam) z M

noncomputable section
namespace Trace
variable (s : Trace F M)
abbrev A := Layout.Labels s.p
abbrev E := Link s.A (n+n)
abbrev line := lines x (Layout.table s.p)
abbrev y (e : s.E) := s.z (.inl e)
abbrev ins (a : s.A) (k : Fin (n+1)) := s.y (a,input k)
abbrev outs (a : s.A) (k : Fin (n+1)) := s.y (a,output k)
abbrev head (a : s.A) (i : Fin n) :=
  ((s.p i).headBand i a.1).useAt (x a.1) a.2
abbrev tail (a : s.A) (i : Fin n) :=
  ((s.p i).tailBand i a.1).useAt (x a.1) a.2

theorem bal : Circulation s.line.wire s.y := contract s.round.conserved
theorem nn (e : s.E) : 0 ≤ s.y e := s.round.nn _
theorem valid {a : s.A} {k} (h : s.y (a,k) ≠ 0) : 0 < a.2.val ∧ a.2.val ≤ x a.1 :=
  by
    have hp : 0 < 2 * portion (cuts x (Layout.table s.p)) x a := Gates.positive s.round (e := (a,k)) h
    exact Network.Portions.active (pos_of_mul_pos_right hp (by decide))

theorem input_eq (a : s.A) (i : Fin n) : s.line.action a (Fin.natAdd n i) = s.head a i := by
  simp only [line,lines,Layout.table,Fin.addCases_right,head]

theorem output_eq (a : s.A) (i : Fin n) : s.line.action a (Fin.castAdd n i.rev) = s.tail a i := by
  simp only [line,lines,Layout.table,Fin.addCases_left,tail]
  rw [Fin.rev_rev]

theorem mid (a : s.A) : s.ins a 0 = s.outs a 0 := by
  unfold ins outs
  rw [middle]

theorem color {a : s.A} (h : s.ins a 0 ≠ 0) : a.1.1 ∈ M ↔ a.1.2 ∈ M := by
  have he : input (0 : Fin (n+1)) = Layout.center n := by ext; simp [input,Layout.center]
  have hc : ∀ k ∈ s.line.left (Layout.center n) (a,input 0) ::
      s.line.leg (Layout.center n) (a,input 0),
      s.line.left (Layout.center n) (a,input 0) ∈ M ↔ k ∈ M := s.joined.1 (a,input 0) h
  simp only [he,Line.left,Line.leg,le_refl,ite_true] at hc
  exact hc (s.line.arc a).2 (by simp)

theorem required (i : Fin n) : s.z (.inr (i,0)) ≠ 0 :=
  ((Gates.labels s.round (i,0)).1 rfl).trans_ne one_ne_zero

theorem incoming {g : Gate n} (hg : s.z (.inr g) ≠ 0) :
    ∃ e, (s.line.wire e).2 = .inr g ∧ s.y e ≠ 0 := by
  have he := (Gates.labels s.round g).2.1
  obtain ⟨e,hi,ho,_⟩ := used_label _ (fun e => s.round.integral (.inl e))
    (he.trans_le (Gates.labels s.round g).2.2.2)
    (((s.round.nn _).lt_of_ne (Ne.symm hg)).trans_eq he.symm)
  exact ⟨e,hi,ho.trans_ne one_ne_zero⟩

theorem outgoing {g : Gate n} (hg : s.z (.inr g) ≠ 0) :
    ∃ e, (s.line.wire e).1 = .inr g ∧ s.y e ≠ 0 := by
  have he := (Gates.labels s.round g).2.2.1
  obtain ⟨e,hi,ho,_⟩ := used_label _ (fun e => s.round.integral (.inl e))
    (he.trans_le (Gates.labels s.round g).2.2.2)
    (((s.round.nn _).lt_of_ne (Ne.symm hg)).trans_eq he.symm)
  exact ⟨e,hi,ho.trans_ne one_ne_zero⟩

theorem entered {g : Gate n} {e : s.E} (hi : (s.line.wire e).2 = .inr g) (ho : s.y e ≠ 0) :
    s.z (.inr g) ≠ 0 :=
  ((label_for (d := fun e => (s.line.wire e).2) (x := s.y)
    (fun e => s.round.integral (.inl e)) hi ho).trans_eq (Gates.labels s.round g).2.1).ne'

include s in
theorem walks : WalkMarks f M := by
  intro i
  obtain ⟨e,he,h⟩ := s.incoming (s.required i)
  obtain ⟨d,hd,h'⟩ := s.outgoing (s.required i)
  have hc := (s.joined.2 _ (s.required i) _ _ he hd h h').2.1
  have hc' : ∀ k ∈ ((f i).i :: (f i).l).toFinset,
      s.line.right (Layout.center n) e ∈ M ↔ k ∈ M := hc
  exact fun a ha b hb => (hc' _ hb).mp ∘ (hc' _ ha).mpr

end Trace
end

end ATSP.Deletion
