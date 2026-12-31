/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Grid
import Mathlib.Tactic.Linarith

/-! # Charging many selected levels without charging an arc twice -/

@[expose] public section
namespace ATSP.Reduction

variable {V : Type*}

def edges (ps qs : List (Piece V)) := arcs ps ++ arcs qs
def energy (c : DirectedMetric V) (ps qs : List (Piece V)) := bill c ps + bill c qs

theorem toll_nonneg {g : V × V → ℚ} (hg : ∀ e, 0 ≤ g e) (es : List (V × V)) :
    0 ≤ toll g es := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih => rw [toll_cons]; exact add_nonneg (hg e) ih

theorem energy_eq (c : DirectedMetric V) (ps qs : List (Piece V)) :
    energy c ps qs = toll (fun e => c.cost e.1 e.2) (edges ps qs) := by
  rw [energy,bill_toll,bill_toll,edges,toll_append]

theorem energy_nonneg (c : DirectedMetric V) (ps qs : List (Piece V)) :
    0 ≤ energy c ps qs := by
  rw [energy_eq]
  exact toll_nonneg (fun _ => c.nonneg _ _) _

theorem edge_mem {U : Finset V} {ps qs : List (Piece V)} {e : V × V}
    (hp : Within U ps) (hq : Within U qs) (he : e ∈ edges ps qs) : e.1 ∈ U ∧ e.2 ∈ U := by
  rcases List.mem_append.mp he with he|he
  · exact ⟨hp _ (ends_mem he).1,hp _ (ends_mem he).2⟩
  · exact ⟨hq _ (ends_mem he).1,hq _ (ends_mem he).2⟩

theorem hits_zero {f : V → ℕ} {k : ℕ} {es : List (V × V)} (h : ∀ e ∈ es, ¬jumps f k e) :
    hits f k es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.forall_mem_cons] at h
    rw [hits_cons,ite_eq_right h.1,ih h.2,zero_add]

namespace Grid

variable {c : DirectedMetric V} {U : Finset V} (G : Grid c U)

def discount (K : Finset ℕ) (e : V × V) :=
  G.D*c.cost e.1 e.2 - (K.filter (fun k => jumps G.f k e)).card

theorem discount_nonneg (K : Finset ℕ) (e : V × V) : 0 ≤ G.discount K e := by
  apply sub_nonneg.mpr
  have hh : K.filter (fun k => jumps G.f k e) ⊆ Finset.Ioc (G.f e.1) (G.f e.2) :=
    fun k hk => Finset.mem_Ioc.mpr (Finset.mem_filter.mp hk).2
  have hh' := Finset.card_le_card hh
  rw [Nat.card_Ioc] at hh'
  apply le_trans (Nat.cast_le.mpr hh')
  by_cases h : G.f e.1 ≤ G.f e.2
  · rw [Nat.cast_sub h]
    linarith only [G.jump e.1 e.2]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    exact mul_nonneg G.pos.le (c.nonneg _ _)

theorem discount_sum (K : Finset ℕ) (es : List (V × V)) :
    toll (G.discount K) es =
      G.D*toll (fun e => c.cost e.1 e.2) es - (∑ k ∈ K, hits G.f k es : ℕ) := by
  induction es with
  | nil => simp [toll,hits]
  | cons e es ih =>
    simp only [toll_cons,discount,hits_cons,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,ih,Nat.cast_add]
    linarith

theorem room (K : Finset ℕ) (ps qs : List (Piece V)) :
    toll (G.discount K) (edges ps qs) =
      G.D*energy c ps qs - (∑ k ∈ K, hits G.f k (edges ps qs) : ℕ) := by
  rw [G.discount_sum,energy_eq]

theorem capacity (ps qs : List (Piece V)) :
    ((∑ k ∈ G.levels, hits G.f k (edges ps qs) : ℕ):ℚ) ≤ G.D*energy c ps qs := by
  have h := toll_nonneg (G.discount_nonneg G.levels) (edges ps qs)
  rw [G.room] at h
  exact sub_nonneg.mp h

end Grid
end ATSP.Reduction
