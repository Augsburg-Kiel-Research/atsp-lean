/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Blocks
import CslibFrontier.Algorithms.Lean.MaxFlow.Menger

/-! # Two paths with disjoint collections of positive shores

Apply directed vertex Menger to the graph on maximal positive blocks and
two copies of each unpriced internal vertex. A cut consisting of a single
copy cannot separate the terminals. A cut consisting of a single block
would contradict the avoiding path for that block.
-/

@[expose] public section
namespace ATSP.Path
open Finset Prices Cslib.Algorithms.Lean.MaxFlow

private theorem simple {U : Type*} (G : Digraph U) (A : U → Prop) {s t : U}
    (ht : A t) (h : Relation.ReflTransGen (fun u v => A u ∧ A v ∧ G.Adj u v) s t) :
    ∃ p, G.IsDipath s t p ∧ ∀ u ∈ p, A u := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[t],⟨by simp,rfl,rfl,List.isChain_singleton _⟩,by simp [ht]⟩
  | @head u v he _ ih =>
    obtain ⟨p,⟨nd,hv,hl,hc⟩,ok⟩ := ih
    by_cases h : u ∈ p
    · obtain ⟨l,r,rfl⟩ := List.append_of_mem h
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hl
      exact ⟨u :: r,⟨nd.of_append_right,rfl,hl,(List.isChain_append.mp hc).2.1⟩,
        fun j hj => ok j (List.mem_append_right l hj)⟩
    · refine ⟨u :: p,⟨List.nodup_cons.mpr ⟨h,nd⟩,rfl,?_,?_⟩,?_⟩
      · rw [List.getLast?_cons,hl]
        rfl
      · rw [List.isChain_cons]
        exact ⟨by simpa [hv] using he.2.2,hc⟩
      · simpa only [List.forall_mem_cons] using And.intro he.1 ok

variable {V : Type*} [DecidableEq V] {s t : V} {x : Amount V}
variable {Y : Shore {s,t} → ℚ} {tag : V → Bool → Block V}

private def graph (x : Amount V) (tag : V → Bool → Block V) : Digraph (Block V) where
  Adj A B := ∃ (i j : V) (b c : Bool), 0 < x (i,j) ∧ tag i b = A ∧ tag j c = B

private theorem Blocks.hit (H : Blocks s t x Y tag) {T : Finset (Block V)}
    (cut : (graph x tag).IsVertexCut ({s},true) ({t},true) T)
    (b : Bool) (S : Finset V) (h : Avoids x S s t) :
    ∃ u, u ∉ S ∧ tag u b ∈ T := by
  by_contra hn
  have ok (i : V) (hi : i ∉ S) : tag i b ∉ T := fun ht => hn ⟨i,hi,ht⟩
  let R (A B : Block V) := A ∉ T ∧ B ∉ T ∧ (graph x tag).Adj A B
  have hr : Relation.ReflTransGen R (tag s b) (tag t b) := by
    refine Relation.ReflTransGen.lift (fun i => tag i b) ?_ _ _ h
    intro i j he
    exact ⟨ok i he.1,ok j he.2.1,i,j,b,b,he.2.2,rfl,rfl⟩
  rw [H.source,H.sink] at hr
  obtain ⟨p,hp,hgood⟩ := simple _ (fun u => u ∉ T) cut.2.1 hr
  obtain ⟨u,hu,ht⟩ := cut.2.2 p hp
  exact hgood u hu ht

variable [Fintype V]

private theorem Blocks.paths (H : Blocks s t x Y tag) (hx : PathFeasible s t x)
    (ha : ∀ S, 0 < Y S → Avoids x S.val s t) :
    ∃ P : Fin 2 → List (Block V), (∀ i, (graph x tag).IsDipath ({s},true) ({t},true) (P i)) ∧
      Digraph.InternallyDisjoint ({s},true) ({t},true) P := by
  apply (exists_internallyDisjoint_iff_forall_isVertexCut _ _ _ _).mpr
  intro T cut
  by_contra! h
  have eq := card_le_one.mp (show T.card ≤ 1 by omega)
  have he : Avoids x ∅ s t :=
    Relation.ReflTransGen.mono (fun _ _ h => ⟨notMem_empty _,notMem_empty _,h⟩)
      _ _ (from_source hx t)
  obtain ⟨u,_,hu⟩ := H.hit cut false ∅ he
  let b := !(tag u false).2
  obtain ⟨v,_,hv⟩ := H.hit cut b ∅ he
  have hvs : v ≠ s := fun hs => cut.1 (by simpa only [hs,H.source] using hv)
  have hvt : v ≠ t := fun ht => cut.2.1 (by simpa only [ht,H.sink] using hv)
  have hb : (tag v b).2 ≠ b := by
    rw [eq _ hv _ hu]
    simp [b]
  obtain ⟨S,hS,heq⟩ := H.rigid v b hvs hvt hb
  obtain ⟨w,hw,ht⟩ := H.hit cut b S.val (ha _ hS)
  apply hw
  rw [← heq,eq _ hv _ ht]
  exact H.mem w b

def InSet (x : Amount V) (D : Finset V) : V → V → Prop :=
  Relation.ReflTransGen (fun u v => u ∈ D ∧ v ∈ D ∧ 0 < x (u,v))

private def region (tag : V → Bool → Block V) (p : List (Block V)) : Finset V := by
  classical
  exact univ.filter (fun i => ∃ j b, tag j b ∈ p ∧ i ∈ (tag j b).1)

private theorem region_iff {p : List (Block V)} {i : V} :
    i ∈ region tag p ↔ ∃ j b, tag j b ∈ p ∧ i ∈ (tag j b).1 := by
  simp [region]

/-- Every positive shore that touches the allowed set lies entirely in it. -/
def Saturated (Y : Shore {s,t} → ℚ) (D : Finset V) : Prop :=
  ∀ S, 0 < Y S → (∃ i ∈ D, i ∈ S.val) → S.val ⊆ D

private theorem Blocks.saturated (H : Blocks s t x Y tag) (p : List (Block V)) :
    Saturated Y (region tag p) := by
  rintro S hs ⟨i,hi,his⟩
  obtain ⟨j,b,hp,hj⟩ := region_iff.mp hi
  exact fun _ h => region_iff.mpr ⟨j,b,hp,(H.paid j b S hs ⟨i,hj,his⟩).2.1 h⟩

private theorem Blocks.lift (H : Blocks s t x Y tag)
    {p : List (Block V)} (hp : (graph x tag).IsDipath ({s},true) ({t},true) p) :
    InSet x (region tag p) s t := by
  let D := region tag p
  have within (i : V) (b : Bool) (hi : tag i b ∈ p) (u) (hu : u ∈ (tag i b).1)
      (v) (hv : v ∈ (tag i b).1) : InSet x D u v :=
    Relation.ReflTransGen.mono
      (fun _ _ h => ⟨region_iff.mpr ⟨i,b,hi,h.1⟩,region_iff.mpr ⟨i,b,hi,h.2.1⟩,h.2.2⟩)
      _ _ (H.strong i b u hu v hv)
  have lift_aux (l : List (Block V)) (hs : l ⊆ p)
      (hl : l.getLast? = some ({t},true)) (hc : l.IsChain (graph x tag).Adj)
      (u : V) (hh : ∃ b, l.head? = some (tag u b)) :
      InSet x D u t := by
    induction l generalizing u with
    | nil => simp at hl
    | cons A q ih =>
      obtain ⟨b,hb⟩ := hh
      have ea : A = tag u b := Option.some.inj hb
      cases q with
      | nil =>
        have he : tag u b = ({t},true) := ea.symm.trans (Option.some.inj hl)
        have h : u = t := mem_singleton.mp (show u ∈ ({t} : Finset V) by
          have hm := H.mem u b
          rwa [he] at hm)
        subst u
        exact .refl
      | cons B q =>
        obtain ⟨i,j,c,d,he,ei,ej⟩ := hc.rel
        have hA := hs (show A ∈ A :: B :: q by simp)
        have hB := hs (show B ∈ A :: B :: q by simp)
        have hi : tag i c ∈ p := ei.symm ▸ hA
        have hj : tag j d ∈ p := ej.symm ▸ hB
        have hu : u ∈ (tag i c).1 := by rw [ei,ea]; exact H.mem _ _
        have step : InSet x D i j := .single
          ⟨region_iff.mpr ⟨i,c,hi,H.mem _ _⟩,region_iff.mpr ⟨j,d,hj,H.mem _ _⟩,he⟩
        have rest := ih (fun _ h => hs (List.mem_cons_of_mem _ h)) hl hc.tail j ⟨d,by rw [ej]; rfl⟩
        exact ((within i c hi u hu i (H.mem i c)).trans step).trans rest
  apply lift_aux p (by exact fun _ h => h) hp.2.2.1 hp.2.2.2 s
  exact ⟨true,by rw [H.source]; exact hp.2.1⟩

/-- Two saturated vertex sets, each supporting an s-to-t route. Each
positive price can occur in at most one set. -/
theorem two_regions (hx : PathFeasible s t x)
    {π : V → ℚ} {c : Amount V} (H : System (terminals s t) c x Y π)
    (ha : ∀ S, 0 < Y S → Avoids x S.val s t) :
    ∃ D : Fin 2 → Finset V,
      (∀ i, InSet x (D i) s t) ∧ (∀ i, Saturated Y (D i)) ∧
      ∀ S, 0 < Y S → Disjoint (D 0) S.val ∨ Disjoint (D 1) S.val := by
  obtain ⟨tag,h⟩ := blocks H
  obtain ⟨P,hP,pair⟩ := h.paths hx ha
  refine ⟨fun i => region tag (P i),fun i => h.lift (hP i),fun _ => h.saturated _,?_⟩
  intro S hs
  by_contra! bad
  obtain ⟨u,hu,h₁⟩ := not_disjoint_iff.mp bad.1
  obtain ⟨v,hv,h₂⟩ := not_disjoint_iff.mp bad.2
  obtain ⟨i,b,hi,hi'⟩ := region_iff.mp hu
  obtain ⟨j,c,hj,hj'⟩ := region_iff.mp hv
  have he := h.agree hs ⟨u,hi',h₁⟩ ⟨v,hj',h₂⟩
  rw [← he] at hj
  have hst := pair (show (0 : Fin 2) ≠ 1 by decide) _ hi hj
  have out := disjoint_left.mp S.property.2 h₁
  rcases hst with e|e
  · rw [e] at hi'
    exact out (by simp [mem_singleton.mp (show u ∈ ({s} : Finset V) from hi')])
  · rw [e] at hi'
    exact out (by simp [mem_singleton.mp (show u ∈ ({t} : Finset V) from hi')])

end ATSP.Path
