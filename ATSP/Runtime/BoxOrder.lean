/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.ProdSigma
public import Mathlib.Data.List.Dedup

/-! # Explicit index orders for the rational LPs

A vertex order determines the order of every row and column by tagged
append and Cartesian product. Proof fields certify that each index
appears exactly once. No representative of a quotient is extracted.
-/

@[expose] public section
namespace ATSP.Runtime.BoxLP

structure Order (U : Type) where
  items : List U
  nodup : items.Nodup
  full : ∀ i, i ∈ items

attribute [class] Order

variable {U W : Type}

@[instance_reducible] def Order.ofList [DecidableEq U] (xs : List U) (full : ∀ i, i ∈ xs) : Order U :=
  ⟨xs.dedup,List.nodup_dedup xs,fun i => List.mem_dedup.mpr (full i)⟩

theorem Order.length [Fintype U] (r : Order U) : r.items.length = Fintype.card U := by
  classical
  have eq : r.items.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (r.full i)
  rw [← List.toFinset_card_of_nodup r.nodup,eq,Finset.card_univ]

@[instance_reducible] def Order.sum (r : Order U) (s : Order W) : Order (U ⊕ W) := by
  refine ⟨r.items.map Sum.inl ++ s.items.map Sum.inr,?_,?_⟩
  · refine List.nodup_append.mpr ⟨r.nodup.map (fun _ _ => Sum.inl.inj),
      s.nodup.map (fun _ _ => Sum.inr.inj),?_⟩
    rintro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    simp
  · rintro (a|b)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨a,r.full _,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨b,s.full _,rfl⟩)

@[instance_reducible] def Order.prod (r : Order U) (s : Order W) : Order (U × W) :=
  ⟨r.items.product s.items,r.nodup.product s.nodup,fun _ =>
    List.mem_product.mpr ⟨r.full _,s.full _⟩⟩

@[instance_reducible] def Order.option (r : Order U) : Order (Option U) := by
  refine ⟨none :: r.items.map some,List.nodup_cons.mpr ⟨?_,r.nodup.map (fun _ _ => Option.some.inj)⟩,?_⟩
  · simp
  · rintro (_|i)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,r.full _,rfl⟩)

@[instance_reducible] def unitOrder : Order Unit := ⟨[()],by simp,by simp⟩

@[instance_reducible] def finOrder (n : ℕ) : Order (Fin n) :=
  ⟨List.finRange n,List.nodup_finRange n,fun _ => List.mem_finRange _⟩

@[instance_reducible] def boolOrder : Order Bool := ⟨[false,true],by simp,by intro i; cases i <;> simp⟩

instance : Order Unit := unitOrder
instance (n : ℕ) : Order (Fin n) := finOrder n
instance : Order Bool := boolOrder
instance [r : Order U] [s : Order W] : Order (U ⊕ W) := r.sum s
instance [r : Order U] [s : Order W] : Order (U × W) := r.prod s
instance [r : Order U] : Order (Option U) := r.option

end ATSP.Runtime.BoxLP
