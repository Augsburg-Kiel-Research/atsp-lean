/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Reach
public import ATSP.Path.Backwards
import Mathlib.Data.List.ProdSigma

/-! # Computing the strong components and positive boundary labels

All lists use a supplied order of the true vertices. Reachability tests
work on strictly positive directed arcs, including arcs of zero toll.
The only artificial incidences are at the source and sink.
-/

set_option synthInstance.maxSize 4096
@[expose] public section
namespace ATSP.Runtime.Return
open Finset Path

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {vs : List V}

section Search
variable {A : Type*} {L : List A} {test : A → Bool}

theorem found (full : ∀ a, a ∈ L) (ok : ∃ a, test a = true) :
    (L.find? test).isSome := by
  cases h : L.find? test with
  | none =>
    obtain ⟨a,ha⟩ := ok
    exact (List.find?_eq_none.mp h a (full a) ha).elim
  | some _ => rfl

def pick (full : ∀ a, a ∈ L) (test : A → Bool) (ok : ∃ a, test a = true) :=
  (L.find? test).get (found full ok)

theorem pick_spec (full : ∀ a, a ∈ L) (ok : ∃ a, test a = true) :
    test (pick full test ok) = true :=
  List.find?_some (Option.some_get (found full ok)).symm

/-- Filter a complete list by a computable test for a subtype. -/
def sublist (L : List A) {P : A → Prop} (test : A → Bool)
    (ht : ∀ i, test i ↔ P i) : List {i // P i} :=
  (L.filter test).attachWith P (fun i hi => (ht i).mp (List.mem_filter.mp hi).2)

theorem sublist_full (full : ∀ a, a ∈ L) {P : A → Prop}
    (ht : ∀ i, test i ↔ P i) (i : {i // P i}) : i ∈ sublist L test ht := by
  rw [sublist,List.mem_attachWith]
  exact List.mem_filter.mpr ⟨full _,(ht i.val).mpr i.property⟩

end Search

def region (x : Amount V) (v : V) :=
  Reach.component (fun i j => 0 < x (i,j)) v

theorem region_eq (x : Amount V) (v : V) : region x v = component x v := by
  ext i
  rw [region,Reach.component_iff,mem_component]
  exact and_comm

theorem in_region (x : Amount V) (v : V) : ∃ i, decide (i ∈ region x v) = true :=
  ⟨v,decide_eq_true (by rw [region_eq]; exact self_component x v)⟩

def representative (full : ∀ i, i ∈ vs) (x : Amount V) (v : V) :=
  pick full (fun i => decide (i ∈ region x v)) (in_region x v)

theorem representative_eq (full : ∀ i, i ∈ vs) (x : Amount V) (v : V) :
    component x (representative full x v) = component x v := by
  have hm : representative full x v ∈ region x v :=
    of_decide_eq_true (pick_spec (test := fun i => decide (i ∈ region x v))
      full (in_region x v))
  rw [region_eq] at hm
  exact component_eq hm

def roots (full : ∀ i, i ∈ vs) (x : Amount V) :=
  univ.image (representative full x)

theorem roots_spec (full : ∀ i, i ∈ vs) (x : Amount V) :
    Representatives x (roots full x) := by
  constructor
  · intro i hi j hj he
    obtain ⟨a,_,rfl⟩ := mem_image.mp (show i ∈ roots full x from hi)
    obtain ⟨b,_,rfl⟩ := mem_image.mp (show j ∈ roots full x from hj)
    rw [representative_eq,representative_eq] at he
    have eq : region x a = region x b := by rw [region_eq,region_eq,he]
    unfold representative pick
    simp only [eq]
  · intro i
    exact ⟨_,mem_image_of_mem _ (mem_univ i),by
      rw [representative_eq]; exact self_component x i⟩

def members (vs : List V) (R : Finset V) : List R :=
  sublist vs (fun v => decide (v ∈ R)) (fun _ => decide_eq_true_iff)

omit [Fintype V] in
theorem members_full (full : ∀ i, i ∈ vs) (R : Finset V) (v : R) :
    v ∈ members vs R := sublist_full full _ _

def internal (vs : List V) (x : Amount V) (v : V) : List (component x v) :=
  sublist vs (fun i => decide (i ∈ region x v))
    (fun i => by rw [decide_eq_true_eq,region_eq])

theorem internal_full (full : ∀ i, i ∈ vs) (x : Amount V) (v : V) (i : component x v) :
    i ∈ internal vs x v := sublist_full full _ _

def labels (vs : List V) (x : Amount V) (v : V) : List (Labels (component x v)) :=
  internal vs x v ×ˢ (none :: vs.map some)

theorem labels_full (full : ∀ i, i ∈ vs) (x : Amount V) (v : V)
    (a : Labels (component x v)) : a ∈ labels vs x v := by
  refine List.mem_product.mpr ⟨internal_full full _ _ _,?_⟩
  cases a.2 with
  | none => exact List.mem_cons_self
  | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,full i,rfl⟩)

/-- An exterior vertex contributes a label only when the corresponding
original arc has positive mass. -/
def weight (x : Amount V) (v u : V) (f : Amount V) :
    Labels (component x v) → ℚ
  | (i,none) => if i.val = u then 1 else 0
  | (i,some j) => if j ∈ region x v then 0 else f (j,i.val)

theorem weight_eq (x : Amount V) (v u : V) (f : Amount V) :
    weight x v u f = portWeight (component x v) u f := by
  funext a
  rcases a with ⟨i,_|j⟩
  · rfl
  · simp only [weight,portWeight,region_eq]

def exits (vs : List V) (hx : PathFeasible s t x) (v : V) : List (Exits hx v) :=
  sublist (labels vs x v) (fun a => decide (0 < weight x v t (fun p => x p.swap) a))
    (fun a => by rw [decide_eq_true_eq,weight_eq]; rfl)

def entrances (vs : List V) (hx : PathFeasible s t x) (v : V) : List (Entrances hx v) :=
  sublist (labels vs x v) (fun a => decide (0 < weight x v s x a))
    (fun a => by rw [decide_eq_true_eq,weight_eq]; rfl)

theorem exits_full (full : ∀ i, i ∈ vs) (hx : PathFeasible s t x) (v : V)
    (a : Exits hx v) : a ∈ exits vs hx v := sublist_full (labels_full full x v) _ _

theorem entrances_full (full : ∀ i, i ∈ vs) (hx : PathFeasible s t x) (v : V)
    (a : Entrances hx v) : a ∈ entrances vs hx v := sublist_full (labels_full full x v) _ _

end ATSP.Runtime.Return
