/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card

/-!
# Four marked vertices and an admissible triple (Appendix E)

Call an ordered pair blocked by k if *every* available path uses k. This
avoids an update loop over chosen paths. When no path visits all four marks,
a blocked pair can be split at its blocker. The two resulting pairs are clean.
-/

@[expose] public section
namespace ATSP.Cover.Marks

abbrev I := Fin 4

def Distinct (i j k l : I) : Prop :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

instance (i j k l : I) : Decidable (Distinct i j k l) := by
  unfold Distinct
  infer_instance

abbrev Blocks := I → I → I → Prop

def SplitRule (B : Blocks) : Prop :=
  ∀ i j k l, Distinct i j k l → B i j k →
    ¬ B i j l ∧ ¬ B i k j ∧ ¬ B i k l ∧ ¬ B k j i ∧ ¬ B k j l

def Good (B : Blocks) (i j k : I) : Prop :=
  ¬ B i j k ∧ ¬ B j k i ∧ ¬ B k i j ∧
  (i = 0 ∨ j = 0 ∨ k = 0 ∨ B i j 0 ∨ B j k 0 ∨ B k i 0)

set_option maxHeartbeats 1000000 in
/-- At least one of the eight cyclic orderings is admissible and includes
the largest mark either on a path or among the three endpoints. -/
theorem triple {B : Blocks} (hs : SplitRule B) :
    ∃ i j k l, Distinct i j k l ∧ Good B i j k := by
  by_contra hn
  have bad (i j k l : I) (hd : Distinct i j k l) : ¬ Good B i j k :=
    fun h => hn ⟨i,j,k,l,hd,h⟩
  have b012 := bad 0 1 2 3 (by decide)
  have b013 := bad 0 1 3 2 (by decide)
  have b021 := bad 0 2 1 3 (by decide)
  have b023 := bad 0 2 3 1 (by decide)
  have b031 := bad 0 3 1 2 (by decide)
  have b032 := bad 0 3 2 1 (by decide)
  have b123 := bad 1 2 3 0 (by decide)
  have b132 := bad 1 3 2 0 (by decide)
  clear bad hn
  have h012 := hs 0 1 2 3 (by decide)
  have h013 := hs 0 1 3 2 (by decide)
  have h021 := hs 0 2 1 3 (by decide)
  have h023 := hs 0 2 3 1 (by decide)
  have h031 := hs 0 3 1 2 (by decide)
  have h032 := hs 0 3 2 1 (by decide)
  have h102 := hs 1 0 2 3 (by decide)
  have h103 := hs 1 0 3 2 (by decide)
  have h120 := hs 1 2 0 3 (by decide)
  have h123 := hs 1 2 3 0 (by decide)
  have h130 := hs 1 3 0 2 (by decide)
  have h132 := hs 1 3 2 0 (by decide)
  have h201 := hs 2 0 1 3 (by decide)
  have h203 := hs 2 0 3 1 (by decide)
  have h210 := hs 2 1 0 3 (by decide)
  have h213 := hs 2 1 3 0 (by decide)
  have h230 := hs 2 3 0 1 (by decide)
  have h231 := hs 2 3 1 0 (by decide)
  have h301 := hs 3 0 1 2 (by decide)
  have h302 := hs 3 0 2 1 (by decide)
  have h310 := hs 3 1 0 2 (by decide)
  have h312 := hs 3 1 2 0 (by decide)
  have h320 := hs 3 2 0 1 (by decide)
  have h321 := hs 3 2 1 0 (by decide)
  clear hs
  unfold Good at *
  grind


theorem Distinct.cases {i j k l : I} (h : Distinct i j k l) (t : I) :
    t = i ∨ t = j ∨ t = k ∨ t = l := by
  unfold Distinct I at *
  omega

variable {V : Type*}

/-- Visit sets of interval paths. Cutting a simple path at an internal vertex
gives two admissible visit sets excluding the opposite endpoint. -/
structure Paths (V : Type*) where
  route : V → V → Finset V → Prop
  exists_route : ∀ u v, u ≠ v → ∃ X, route u v X
  endpoints : ∀ {u v X}, route u v X → u ∈ X ∧ v ∈ X
  split : ∀ {u v w X}, route u v X → w ∈ X → u ≠ w → v ≠ w →
    ∃ A B, route u w A ∧ route w v B ∧ A ⊆ X ∧ B ⊆ X ∧ v ∉ A ∧ u ∉ B

variable [DecidableEq V]

def Pair (H : Paths V) (m : I → V) : Prop :=
  ∃ (i j k l : I), Distinct i j k l ∧
    ∃ X Y, H.route (m i) (m j) X ∧ H.route (m j) (m i) Y ∧ ∀ r, m r ∈ X

def Triple (H : Paths V) (m : I → V) : Prop :=
  ∃ (i j k l : I), Distinct i j k l ∧
    ∃ X Y Z, H.route (m i) (m j) X ∧ H.route (m j) (m k) Y ∧ H.route (m k) (m i) Z ∧
      m k ∉ X ∧ m i ∉ Y ∧ m j ∉ Z ∧ m 0 ∈ X ∪ Y ∪ Z

/-- The selected support walk either closes a path through all four marks or
uses three paths avoiding their opposite vertices and visiting mark 0. -/
theorem select (H : Paths V) {m : I → V} (hm : Function.Injective m) :
    Pair H m ∨ Triple H m := by
  by_cases h : Pair H m
  · exact .inl h
  right
  let B : Blocks := fun i j k => ∀ X, H.route (m i) (m j) X → m k ∈ X
  have hs : SplitRule B := by
    intro i j k l hd hb
    have hij := hm.ne hd.1
    obtain ⟨X,hX⟩ := H.exists_route _ _ hij
    obtain ⟨Y,hY⟩ := H.exists_route _ _ hij.symm
    have hk := hb X hX
    have hl : m l ∉ X := by
      intro hl
      apply h
      refine ⟨i,j,k,l,hd,X,Y,hX,hY,fun r => ?_⟩
      rcases hd.cases r with rfl | rfl | rfl | rfl
      · exact (H.endpoints hX).1
      · exact (H.endpoints hX).2
      · exact hk
      · exact hl
    obtain ⟨A,C,hA,hC,hax,hcx,hj,hi⟩ := H.split hX hk (hm.ne hd.2.1) (hm.ne hd.2.2.2.1)
    exact ⟨fun f => hl (f _ hX), fun f => hj (f _ hA), fun f => hl (hax (f _ hA)),
      fun f => hi (f _ hC), fun f => hl (hcx (f _ hC))⟩
  obtain ⟨i,j,k,l,hd,h₁,h₂,h₃,h₀⟩ := triple hs
  have avoid {u v w : I} (ha : ¬B u v w) : ∃ X, H.route (m u) (m v) X ∧ m w ∉ X := by
    by_contra hn
    exact ha fun X hX => by_contra fun hw => hn ⟨X,hX,hw⟩
  obtain ⟨X,hX,hx⟩ := avoid h₁
  obtain ⟨Y,hY,hy⟩ := avoid h₂
  obtain ⟨Z,hZ,hz⟩ := avoid h₃
  refine ⟨i,j,k,l,hd,X,Y,Z,hX,hY,hZ,hx,hy,hz,?_⟩
  simp only [Finset.mem_union]
  rcases h₀ with he | he | he | f | f | f
  · exact .inl (.inl (he ▸ (H.endpoints hX).1))
  · exact .inl (.inr (he ▸ (H.endpoints hY).1))
  · exact .inr (he ▸ (H.endpoints hZ).1)
  · exact .inl (.inl (f X hX))
  · exact .inl (.inr (f Y hY))
  · exact .inr (f Z hZ)

end ATSP.Cover.Marks
