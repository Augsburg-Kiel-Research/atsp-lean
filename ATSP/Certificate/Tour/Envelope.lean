/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Distances
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

/-!
# An attainable finite lower bound on the maximum in (10)

It suffices to try the two selected halves for each pair of possible
minimizers. This gives at most 33·|V|² entries per ordered pair. All entries
are available to the gate construction. A larger upper envelope, such as
the full maximum over all halves, also works for the walk inequality.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Table

open Finset

private theorem cells_equal {Ω V : Type*} [Fintype Ω] (N : Names Ω V)
    (ξ δ : ℚ) (v : Location) (n : ℕ) (hn : n < 17) :
    (v.cell n).eval (N.point ξ δ) = (v.cell n).eval (N.point 0 0) := by
  exact congrArg (fun w : Profile => w.data ⟨n,hn⟩)
    ((N.point_profile ξ δ v).trans (N.point_profile 0 0 v).symm)

theorem scoreAt_independent {Ω V : Type*} [Fintype Ω] (N : Names Ω V)
    (ξ δ : ℚ) (s : Scales.Row) (i j : Profile) (r : ArmChoice) (k : Code) (p : ℚ) :
    scoreAt s (N.point ξ δ) i j r k p = scoreAt s (N.point 0 0) i j r k p := by
  have hh : xAt (N.point ξ δ) i j k = xAt (N.point 0 0) i j k := by
    cases k <;> simp (disch := decide) only [xAt,D1,D2,Vz,Vs,Vw,Expr.eval_add,
      Location.a,Location.b,Location.f,Location.k,Location.d,Location.o,Location.S,cells_equal N ξ δ]
  rw [scoreAt,scoreAt,hh]

namespace Model

variable {I O V : Type*} [Fintype I] [Fintype O] {s : Scales.Row}
    {L : Labels I V s} {R : Labels O V s} {G : Geometry V} (M : Model L R G)

def entry (p : ℚ) (i j x₀ y₀ : V) (r : ArmChoice) (k : Code) :=
  scoreAt s ((M.names x₀ y₀).point 0 0) (M.value x₀ y₀ i) (M.value x₀ y₀ j) r k p

def Dominates (p : ℚ) (U : V → V → ℚ) : Prop :=
  ∀ i j x₀ y₀ r k, M.entry p i j x₀ y₀ r k ≤ U i j

theorem point_box (i j : V) (n : ℕ) :
    0 ≤ (M.names i j).point 0 0 n ∧ (M.names i j).point 0 0 n ≤ 1 :=
  assign_box ⟨le_rfl,zero_le_one⟩ ⟨le_rfl,zero_le_one⟩
    (fun _ => Profile.mean_box (M.probability i j) (fun _ => M.value_box i j _)) n

variable {M} {p : ℚ} {U : V → V → ℚ}

theorem Dominates.nonneg (h : M.Dominates p U) (hs : Bounds s) (hp : 0 ≤ p) (i j : V) :
    0 ≤ U i j := by
  let z := (M.names i j).point 0 0
  have hd : 0 ≤ D1.eval z + D2.eval z := add_nonneg
    (add_nonneg (M.point_box i j _).1 (M.point_box i j _).1)
    (add_nonneg (M.point_box i j _).1 (M.point_box i j _).1)
  have hi := M.value_box i j i
  have hj := M.value_box i j j
  apply le_trans _ (h i j i j .P .P)
  simp only [entry,scoreAt,xAt,yAt,zAt,armAt,mul_zero,add_zero]
  exact add_nonneg (add_nonneg (hi 0).1 (hj 1).1)
    (div_nonneg (add_nonneg (add_nonneg (add_nonneg (hi 4).1 (mul_nonneg hp hd))
      (mul_nonneg (rate_nonneg _) (hi 4).1))
      (mul_nonneg (sub_nonneg.mpr hs.beta) (add_nonneg (hi 8).1 (hj 9).1))) (by norm_num))

def first (i : Fin 3) : ArmChoice :=
  match i.val with
  | 0 => .P | 1 => .S | _ => .Z

def second (i : Fin 11) : Code :=
  match i.val with
  | 0 => .P | 1 => .Q | 2 => .v | 3 => .w | 4 => .r | 5 => .s | 6 => .h
  | 7 => .b | 8 => .m | 9 => .a | _ => .c

private theorem first_surjective (r : ArmChoice) : ∃ i, first i = r := by
  cases r
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

private theorem second_surjective (k : Code) : ∃ i, second i = k := by
  cases k
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨6,rfl⟩
  · exact ⟨7,rfl⟩
  · exact ⟨8,rfl⟩
  · exact ⟨9,rfl⟩
  · exact ⟨10,rfl⟩

variable (M) (p) [Fintype V]

abbrev Options (V : Type*) := V × V × Fin 3 × Fin 11

def envelope (i j : V) : ℚ :=
  (univ : Finset (Options V)).sup' ⟨(i,j,0,0),mem_univ _⟩
    fun t => M.entry p i j t.1 t.2.1 (first t.2.2.1) (second t.2.2.2)

theorem envelope_dominates : M.Dominates p (M.envelope p) := by
  intro i j x₀ y₀ r k
  obtain ⟨a,rfl⟩ := first_surjective r
  obtain ⟨b,rfl⟩ := second_surjective k
  unfold envelope
  exact le_sup' (fun t : Options V => M.entry p i j t.1 t.2.1 (first t.2.2.1) (second t.2.2.2))
    (mem_univ (x₀,y₀,a,b))

theorem envelope_attained (i j : V) :
    ∃ x₀ y₀ r k, M.envelope p i j = M.entry p i j x₀ y₀ r k := by
  unfold envelope
  obtain ⟨⟨a,b,c,d⟩,_,he⟩ := exists_mem_eq_sup'
    (show (univ : Finset (Options V)).Nonempty from ⟨(i,j,0,0),mem_univ _⟩)
    (fun t => M.entry p i j t.1 t.2.1 (first t.2.2.1) (second t.2.2.2))
  exact ⟨a,b,first c,second d,he⟩

theorem options_card (V : Type*) [Fintype V] :
    Fintype.card (Options V) = Fintype.card V * (Fintype.card V * (3*11)) := by
  simp only [Options,Fintype.card_prod,Fintype.card_fin]

end Model
end ATSP.Certificate.Tour.Table
