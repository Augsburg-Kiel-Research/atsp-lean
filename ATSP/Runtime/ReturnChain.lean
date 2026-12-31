/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnOrder
public import ATSP.Path.ReturnGraph

/-! # Ordering the components and matching consecutive ports

The prefix argument proves existence and uniqueness. We implement
both directions of each equivalence by searches on the finite lists.
-/

set_option synthInstance.maxSize 4096
@[expose] public section
namespace ATSP.Runtime.Return
open Finset Path Path.Rooted

section Bijection
variable {A B : Type*} {L : List A} {M : List B}

/-- Compile a uniquely specified permutation with an executable inverse. -/
def lookup (left : ∀ a, a ∈ L) (right : ∀ b, b ∈ M) (test : A → B → Bool)
    (ok : ∃ f : A ≃ B, ∀ a b, test a b = true ↔ f a = b) :
    {f : A ≃ B // ∀ a, test a (f a) = true} := by
  have fwd (a : A) : ∃ b, test a b = true := by
    obtain ⟨f,h⟩ := ok
    exact ⟨_,(h a _).mpr rfl⟩
  have back (b : B) : ∃ a, test a b = true := by
    obtain ⟨f,h⟩ := ok
    exact ⟨f.symm b,(h _ _).mpr (f.apply_symm_apply _)⟩
  let g (a) := pick right (test a) (fwd a)
  let k (b) := pick left (fun a => test a b) (back b)
  have hg (a) : test a (g a) = true := pick_spec right (test := test a) (fwd a)
  have hk (b) : test (k b) b = true := pick_spec left (test := fun a => test a b) (back b)
  refine ⟨⟨g,k,?_,?_⟩,hg⟩
  · obtain ⟨f,h⟩ := ok
    exact fun a => f.injective (((h _ _).mp (hk (g a))).trans ((h _ _).mp (hg a)).symm)
  · obtain ⟨f,h⟩ := ok
    exact fun b => ((h _ _).mp (hg (k b))).symm.trans ((h _ _).mp (hk b))

end Bijection

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {hx : PathFeasible s t x} {R : Finset V} {vs : List V}

def follows (x : Amount V) (s t v w : V) :=
  let D := region x v
  let E := region x w
  decide ((t ∈ D ∧ s ∈ E) ∨ ∃ i ∈ D, ∃ j ∈ E, j ∉ D ∧ 0 < x (i,j))

theorem follows_iff (x : Amount V) (s t v w : V) :
    follows x s t v w ↔ Step x s t v w := by
  simp only [follows,decide_eq_true_eq,region_eq,Step]
  apply or_congr_right
  constructor
  · rintro ⟨i,hi,j,hj,h⟩
    exact ⟨i,j,hi,hj,h⟩
  · rintro ⟨i,j,hi,hj,h⟩
    exact ⟨i,hi,j,hj,h⟩

def successor (full : ∀ i, i ∈ vs) (hr : Representatives x R) (hx : PathFeasible s t x) :
    {f : Equiv.Perm R // ∀ v, Step x s t v.val (f v).val} := by
  let test := fun v w : R => follows x s t v.val w.val
  have ok : ∃ f : Equiv.Perm R, ∀ v w, test v w = true ↔ f v = w := by
    obtain ⟨f,hf⟩ := next_perm hr hx
    refine ⟨f,fun v w => ?_⟩
    rw [show test v w = true ↔ Step x s t v.val w.val from follows_iff _ _ _ _ _]
    exact ⟨fun h => Subtype.ext (hr.unique (f v).property w.property
      (Step.unique hx (hf v) h)),fun he => he ▸ hf v⟩
  let f := lookup (members_full full R) (members_full full R) test ok
  exact ⟨f.val,fun v => (follows_iff _ _ _ _ _).mp (f.property v)⟩

def pairing (full : ∀ i, i ∈ vs) (hr : Representatives x R) (hx : PathFeasible s t x)
    (v w : R) (step : Step x s t v.val w.val) :
    {f : Exits hx v.val ≃ Entrances hx w.val // ∀ a, Match a (f a)} := by
  let test (a : Exits hx v.val) (b : Entrances hx w.val) :=
    decide ((a.val.2 = none ∧ b.val.2 = none ∧ a.val.1.val = t ∧ b.val.1.val = s) ∨
      (a.val.2 = some b.val.1.val ∧ b.val.2 = some a.val.1.val))
  have iff (a : Exits hx v.val) (b : Entrances hx w.val) : test a b = true ↔ Match a b := by
    simp only [test,decide_eq_true_eq,Match]
  have ok : ∃ f : Exits hx v.val ≃ Entrances hx w.val, ∀ a b, test a b = true ↔ f a = b := by
    obtain ⟨f,hf⟩ := step.pairing hx hr v w
    refine ⟨f,fun a b => ⟨fun h => (hf a).unique ((iff a b).mp h),?_⟩⟩
    intro he
    subst b
    exact (iff a _).mpr (hf a)
  let f := lookup (exits_full full hx v.val) (entrances_full full hx w.val) test ok
  exact ⟨f.val,fun a => (iff a _).mp (f.property a)⟩

def chain (full : ∀ i, i ∈ vs) (hr : Representatives x R) (hx : PathFeasible s t x) :
    Chain hx R :=
  let f := successor full hr hx
  let p := fun v => pairing full hr hx v (f.val v) (f.property v)
  ⟨f.val,f.property,fun v => (p v).val,fun v => (p v).property⟩

def crossings (vs : List V) (hx : PathFeasible s t x) (R : Finset V) :
    List (Crossing hx R) :=
  (members vs R).flatMap (fun v => (exits vs hx v.val).map (Sigma.mk v))

theorem crossings_full (full : ∀ i, i ∈ vs) (hx : PathFeasible s t x) (R : Finset V)
    (a : Crossing hx R) : a ∈ crossings vs hx R :=
  List.mem_flatMap.mpr ⟨a.1,members_full full R _,List.mem_map.mpr ⟨a.2,exits_full full hx _ _,rfl⟩⟩

def couplings (vs : List V) (C : Chain hx R) : List (Rooted.Coupling C) :=
  (crossings vs hx R).flatMap fun a => (exits vs hx (C.next a.1).val).map (Sigma.mk a)

theorem couplings_full (full : ∀ i, i ∈ vs) (C : Chain hx R) (a : Rooted.Coupling C) :
    a ∈ couplings vs C :=
  List.mem_flatMap.mpr ⟨a.1,crossings_full full hx R _,List.mem_map.mpr ⟨a.2,exits_full full hx _ _,rfl⟩⟩

def either {A B : Type*} (a : List A) (b : List B) := a.map Sum.inl ++ b.map Sum.inr

omit [DecidableEq V] [Fintype V] in
theorem either_full {A B : Type*} {a : List A} {b : List B} (ha : ∀ i, i ∈ a)
    (hb : ∀ j, j ∈ b) (k : A ⊕ B) : k ∈ either a b := by
  cases k with
  | inl i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i,ha i,rfl⟩)
  | inr j => exact List.mem_append_right _ (List.mem_map.mpr ⟨j,hb j,rfl⟩)

def tickets (vs : List V) (C : Chain hx R) : List (Ticket C) :=
  let a := crossings vs hx R
  either (none :: a.map some) (either a (either a (either (members vs R) (couplings vs C))))

theorem tickets_full (full : ∀ i, i ∈ vs) (C : Chain hx R) (e : Ticket C) :
    e ∈ tickets vs C := by
  have m := crossings_full full hx R
  exact either_full (by
    rintro (_|a)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,m a,rfl⟩))
    (either_full m (either_full m (either_full (members_full full R) (couplings_full full C)))) e

end ATSP.Runtime.Return
