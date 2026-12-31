/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Criterion
public import ATSP.Deletion.Schedule
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Restriction and scaling of the actual block prices -/

@[expose] public section
namespace ATSP.Local
open Finset ATSP.Path Prices Deletion

variable {V : Type*} [DecidableEq V] [Fintype V] {T B S : Finset V} {x : Amount V}
    {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V} {L : ℚ} {i j : V} {l : List V}

def rawPrice (Y : Shore B → ℚ) (S R : Finset V) :=
  if h : R.Nonempty ∧ Disjoint R B then residual Y S ⟨R,h⟩ else 0

def localPrice (Y : Shore B → ℚ) (S T : Finset V) (L : ℚ) (R : prices Y S T) :=
  rawPrice Y S R.val / L

omit [Fintype V] in
theorem raw_eq (Y : Shore B → ℚ) (S : Finset V) (R : Shore B) :
    rawPrice Y S R.val = residual Y S R := by
  rw [rawPrice,dite_eq_left R.property]

theorem local_nonneg (h : ∀ R, 0 ≤ Y R) (hL : 0 ≤ L) (R : prices Y S T) :
    0 ≤ localPrice Y S T L R := by
  apply div_nonneg _ hL
  unfold rawPrice
  split
  · exact residual_nonneg h _ _
  · exact le_rfl

theorem mem_price {R : Finset V} (hr : R ∈ prices Y S T) :
    R ⊆ T ∧ R.Nonempty ∧ ∃ U : Shore B, U.val = R ∧ 0 < Y U := by
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hr
  have hh := (mem_filter.mp hu).2
  exact ⟨hh.2,U.property.1,U,rfl,(residual_pos.mp hh.1).1⟩

theorem local_shores (h : System 0 (arcCost c) x Y π) (S T : Finset V) :
    Shores x T (prices Y S T) ∧ ∀ R ∈ prices Y S T, incoming x R = 1 := by
  refine ⟨⟨fun _ hr => (mem_price hr).1,?_,?_⟩,?_⟩
  · intro R hr
    obtain ⟨U,rfl,hp⟩ := (mem_price hr).2.2
    exact h.strong _ hp
  · intro R hr Q hq
    obtain ⟨U,rfl,hp⟩ := (mem_price hr).2.2
    obtain ⟨W,rfl,hw⟩ := (mem_price hq).2.2
    exact h.laminar _ _ hp hw
  · intro R hr
    obtain ⟨U,rfl,hp⟩ := (mem_price hr).2.2
    exact h.tight _ hp

variable (ht : Block x Y S T) (h : System 0 (arcCost c) x Y π)
include ht h

theorem restrict_weighted (g : View V) (hg : ∀ R, Disjoint T R → g R = 0) (L : ℚ) :
    weighted (localPrice Y S T L) g = (∑ R, residual Y S R * g R.val) / L := by
  unfold weighted localPrice
  rw [sum_coe_sort (prices Y S T) (fun R => rawPrice Y S R / L * g R)]
  rw [prices,sum_image (fun _ _ _ _ he => Subtype.ext he),sum_filter,div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun R _ => ?_
  rw [raw_eq]
  rcases (residual_nonneg h.nonneg S R).eq_or_lt with hz|hp
  · simp [← hz]
  by_cases hd : Disjoint T R.val
  · simp [hg _ hd]
  have hy := residual_pos.mp hp
  rw [ite_eq_left ⟨hp,ht.whole h hy.1 hy.2 hd⟩]
  ring

theorem restrict_coverage (hl : Route x T i j l) (L : ℚ) :
    weighted (localPrice Y S T L) (see i l) = coverage (residual Y S) i l / L :=
  restrict_weighted ht h _ (fun _ hd => hit_of_disjoint hl hd) L

theorem restrict_tariff (hi : i ∈ T) (hj : j ∈ T) (L : ℚ) :
    tariff (localPrice Y S T L) i j = ATSP.Path.toll Y i j / L := by
  let g (R : Finset V) := (enters R (i,j) + enters R (j,i)) / 2
  have hz (R) (hd : Disjoint T R) : g R = 0 := by
    simp [g,enters,disjoint_left.mp hd hi,disjoint_left.mp hd hj]
  rw [ht.toCell.edge h.nonneg hi hj,← show weighted (localPrice Y S T L) g =
      tariff (localPrice Y S T L) i j by simp only [weighted,g,tariff,mul_div_assoc]]
  rw [restrict_weighted ht h g hz]
  simp only [g,ATSP.Path.toll,mul_div_assoc]

theorem restrict_fare (hl : Route x T i j l) (L : ℚ) :
    fare (localPrice Y S T L) i l = Network.charge (ATSP.Path.toll Y) i l / L := by
  unfold fare
  induction l generalizing i with
  | nil => simp [Network.charge]
  | cons u l ih =>
    rw [Network.charge,Network.charge,ih hl.tail,restrict_tariff ht h hl.start hl.tail.start,add_div]

theorem unscale (H : Candidate x T) {U : T → T → ℚ} {p : ℚ} (hl : 0 < L)
    (good : H.Good (localPrice Y S T L) U p) :
    let q : Node x Y := ⟨S,T,ht,H.start,H.stop,H.trail,H.path⟩
    L * (2+p+1/100000000-U H.start H.stop) + q.W ≤ (717/200)*q.A := by
  unfold Candidate.Good Candidate.value score at good
  rw [restrict_coverage ht h H.path,restrict_fare ht h H.path,
    ← mul_div_assoc,← sub_div,le_div_iff₀ hl] at good
  change _ + Network.charge (ATSP.Path.toll Y) H.start H.trail ≤
    _ * coverage (residual Y S) H.start H.trail
  unfold Certificate.Tour.B at good
  linarith only [good]

end ATSP.Local
