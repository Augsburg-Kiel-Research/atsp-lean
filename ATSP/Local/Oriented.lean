/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.AllCodes
public import ATSP.Local.Threshold
public import ATSP.Local.Mirror

/-! # Instantiating either orientation of a priced schedule -/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path Scaled

variable {V : Type*} [DecidableEq V] [Fintype V] {B S : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {n : ℕ} {f : Fin n → Node x Y}
    {g : Fin n → Node (rev x) Y} {π : V → ℚ} {c : DirectedMetric V}
    {F : Control f S} {i : Fin n} {P : Finset ℚ} {σ τ : ℚ} {r : Lines}

abbrev Line := Finset ℚ → ℚ × ℚ

def evalAt (u : Line) (P : Finset ℚ) (σ : ℚ) := (u P).1 + σ*(u P).2

inductive Oriented (F : Control f S) (i : Fin n) : Line → Prop
  | regular (L : ℚ) (hd : Diameter x Y (f i).zone (f i).i (f i).j L) :
      Oriented F i (fun P => ordinaryLines F i L P false)
  | direct {S' T : Finset V} (hc : Clear F i)
      (a : GenericDecision x (F.lower i) Y S' T) (ht : Block x Y S' T) (hp : a.Direct (f i)) :
      Oriented F i (fun P => a.lines P false)
  | back {S' T : Finset V} {ρ : Amount V} (hc : Clear F i)
      (he : ρ = opposite x (F.lower i))
      (a : GenericDecision (rev x) ρ Y S' T) (ht : Block (rev x) Y S' T) (hp : a.Back (f i)) :
      Oriented F i (fun P => a.lines P true)

theorem GenericPriced.direct (h : GenericPriced F i r) : Oriented F i (fun P => r P false) := by
  cases h with
  | regular L hd => exact .regular L hd
  | forward hc a hi hj hl => exact .direct hc a (f i).block ⟨rfl,hi,hj,hl⟩
  | backward hc a hi hj hl => exact .back hc rfl a (reverse_block (f i).block) ⟨rfl,hi,hj,hl⟩

theorem rev_exit (F : Control f S) (m : ∀ i, Mirror (f i) (g i)) (i) (o : Bool) :
    exit (reverseControl F m) i o = exit F i (!o) := by
  cases o <;> simp only [exit,lowerAt,rev_lower,(m i).zone,Bool.false_eq_true,↓reduceIte,
    Bool.not_true,Bool.not_false,opposite_twice]

theorem rev_enabled (F : Control f S) (m : ∀ i, Mirror (f i) (g i)) (i) (P) :
    enabled (reverseControl F m) i P false = enabled F i P true := by
  apply Bool.eq_iff_iff.mpr
  simp only [enabled,decide_eq_true_eq,rev_above,rev_exit,Bool.not_false]

theorem rev_pattern (m : ∀ i, Mirror (f i) (g i)) {q : Scale.Test}
    (hq : q ∈ Scale.tests (thresholds F)) :
    ValidPattern (reverseControl F m) (Scale.patternQ (thresholds F) q) q.1 (1/q.1) := by
  have eq : thresholds (reverseControl F m) = thresholds F := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨j,o⟩,_,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨(j,!o),mem_univ _,congrArg (fun x : ℚ => 1/x) (rev_exit F m j o).symm⟩
    · intro hz
      obtain ⟨⟨j,o⟩,_,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨(j,!o),mem_univ _,by simp only [rev_exit,Bool.not_not]⟩
  rw [← eq] at hq ⊢
  exact valid_pattern hq

theorem GenericPriced.reverse (hp : GenericPriced F i r) (m : ∀ i, Mirror (f i) (g i))
    (h : System 0 (arcCost c) x Y π) :
    Oriented (reverseControl F m) i (fun P => r P true) := by
  cases hp with
  | regular L hd =>
    have eq : (fun P => ordinaryLines F i L P true) =
        (fun P => ordinaryLines (reverseControl F m) i L P false) := by
      funext P
      simp only [ordinaryLines,rev_enabled,rev_exit,Bool.not_false,(m i).toll,
        input,lowerAt,rev_lower,(m i).zone,Bool.false_eq_true,↓reduceIte]
    rw [eq]
    refine .regular L ?_
    rw [(m i).zone,(m i).start,(m i).stop]
    exact reverse_diameter h F.feasible (f i).block hd
  | forward hc a hi hj hl =>
    refine .back ((rev_clear F m i).mpr hc) (by rw [rev_lower,opposite_twice]) a
      (f i).block ⟨(m i).zone,(m i).start.trans hj,(m i).stop.trans hi,?_⟩
    rw [(m i).trail,hi,hl]
  | backward hc a hi hj hl =>
    refine .direct ((rev_clear F m i).mpr hc) a (reverse_block (f i).block)
      ⟨(m i).zone,(m i).start.trans hj,(m i).stop.trans hi,?_⟩
    have e := (m i).trail
    rw [hl,List.reverse_reverse] at e
    exact (List.cons.inj e).2

end ATSP.Local
