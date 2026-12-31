/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Blocks
public import ATSP.Runtime.Sparse
public import ATSP.Runtime.BoxOrder
import Mathlib.Data.Finset.Max

/-! # Sparse contraction for the two prescribed-endpoint paths

The block of a vertex is the union of the positive shores containing it,
with the vertex itself included. Laminarity makes this the largest such
shore whenever one exists. Unpriced internal vertices have two copies.
Only the image of the vertex-copy pairs is needed for path packing.
-/

@[expose] public section
namespace ATSP.Runtime.PathPack
open Finset ATSP.Path Prices Prices.Compact

variable {V : Type} [DecidableEq V] [Fintype V] {s t : V} {p : Point V}
    {x c : Amount V} {π : V → ℚ} {i : V}

def active (s t : V) (p : Point V) (i : V) : Finset (Shore {s,t}) :=
  (Sparse.shores p {s,t}).filter fun S => 0 < prices p {s,t} S ∧ i ∈ S.val

theorem active_size (s t : V) (p : Point V) (i : V) :
    (active s t p i).card ≤ Fintype.card V ^ 2 :=
  (card_le_card (filter_subset _ _)).trans (Sparse.count _ _)

theorem mem_active {S : Shore {s,t}} :
    S ∈ active s t p i ↔ 0 < prices p {s,t} S ∧ i ∈ S.val :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨Sparse.present h.1.ne',h⟩⟩

def block (s t : V) (p : Point V) (i : V) : Finset V :=
  insert i ((active s t p i).biUnion Subtype.val)

theorem self (s t : V) (p : Point V) (i : V) : i ∈ block s t p i :=
  mem_insert_self _ _

theorem contains {S : Shore {s,t}} (h : S ∈ active s t p i) :
    S.val ⊆ block s t p i :=
  fun _ hj => mem_insert_of_mem (mem_biUnion.mpr ⟨S,h,hj⟩)

theorem empty_block (h : ¬(active s t p i).Nonempty) : block s t p i = {i} := by
  simp [block,not_nonempty_iff_eq_empty.mp h]

theorem maximal (H : System (terminals s t) c x (prices p {s,t}) π)
    (h : (active s t p i).Nonempty) :
    ∃ S ∈ active s t p i, block s t p i = S.val := by
  obtain ⟨S,hS,best⟩ := exists_max_image _ (fun S : Shore {s,t} => S.val.card) h
  obtain ⟨hs,hi⟩ := mem_active.mp hS
  refine ⟨S,hS,Subset.antisymm ?_ (contains hS)⟩
  apply insert_subset hi
  intro j hj
  obtain ⟨T,hT,hj⟩ := mem_biUnion.mp hj
  obtain ⟨ht,it⟩ := mem_active.mp hT
  rcases H.laminar T S ht hs with hd|sub|sub
  · exact (disjoint_left.mp hd it hi).elim
  · exact sub hj
  · exact (eq_of_subset_of_card_le sub (best _ hT)).symm ▸ hj

/-- The extra Boolean records an unpriced copy. An occupied shore
collapses both copies into a single block, as do the terminals. -/
def tag (s t : V) (p : Point V) (i : V) (b : Bool) : Block V :=
  (block s t p i,if i = s ∨ i = t ∨ 0 < (active s t p i).card then true else b)

theorem blocks (H : System (terminals s t) c x (prices p {s,t}) π) :
    Blocks s t x (prices p {s,t}) (tag s t p) := by
  have terminal {u : V} (hu : u ∈ ({s,t} : Finset V)) : block s t p u = {u} := by
    apply empty_block
    rintro ⟨S,hS⟩
    exact disjoint_left.mp S.property.2 (mem_active.mp hS).2 hu
  refine ⟨fun b => ?_,fun b => ?_,fun i _ => self _ _ _ i,fun i _ => ?_,?_,?_⟩
  · simp [tag,terminal (u := s) (by simp)]
  · simp [tag,terminal (u := t) (by simp)]
  · change Strong x (block s t p i)
    by_cases h : (active s t p i).Nonempty
    · obtain ⟨S,hS,eq⟩ := maximal H h
      rw [eq]
      exact H.strong _ (mem_active.mp hS).1
    rw [empty_block h]
    intro a ha b hb
    rw [mem_singleton.mp ha,mem_singleton.mp hb]
  · intro i b hs ht ne
    have pos : 0 < (active s t p i).card := by
      by_contra hn
      simp [tag,hs,ht,hn] at ne
    obtain ⟨S,hS,eq⟩ := maximal H (card_pos.mp pos)
    exact ⟨S,(mem_active.mp hS).1,eq⟩
  · rintro i b S hs ⟨j,hj,hjs⟩
    change j ∈ block s t p i at hj
    have both : (active s t p i).Nonempty ∧ S.val ⊆ block s t p i := by
      have step (hi : i ∈ S.val) : S ∈ active s t p i := mem_active.mpr ⟨hs,hi⟩
      rcases mem_insert.mp hj with rfl|hj
      · exact ⟨⟨S,step hjs⟩,contains (step hjs)⟩
      obtain ⟨T,hT,hjt⟩ := mem_biUnion.mp hj
      obtain ⟨ht,it⟩ := mem_active.mp hT
      refine ⟨⟨T,hT⟩,?_⟩
      rcases H.laminar S T hs ht with hd|sub|sub
      · exact (disjoint_left.mp hd hjs hjt).elim
      · exact sub.trans (contains hT)
      · exact contains (step (sub it))
    obtain ⟨T,hT,eq⟩ := maximal H both.1
    exact ⟨ite_eq_left (Or.inr (Or.inr (card_pos.mpr both.1))),
      both.2,T,(mem_active.mp hT).1,eq⟩

/-- Restrict the graph to the at most two labels per original vertex. -/
def vertices (s t : V) (p : Point V) : Finset (Block V) :=
  (univ : Finset (V × Bool)).image fun a => tag s t p a.1 a.2

theorem mem_vertices {A : Block V} :
    A ∈ vertices s t p ↔ ∃ i b, tag s t p i b = A := by
  simp [vertices]

theorem tag_mem (s t : V) (p : Point V) (i : V) (b : Bool) :
    tag s t p i b ∈ vertices s t p :=
  mem_vertices.mpr ⟨i,b,rfl⟩

theorem vertices_size (s t : V) (p : Point V) :
    (vertices s t p).card ≤ 2 * Fintype.card V := by
  refine card_image_le.trans_eq ?_
  rw [card_univ,Fintype.card_prod,Fintype.card_bool,Nat.mul_comm]

/-- Number the image from the given vertex order, without choosing a
list representing a finite set. -/
@[instance_reducible] def order (s t : V) (p : Point V) (o : BoxLP.Order V) : BoxLP.Order (vertices s t p) :=
  let f (a : V × Bool) : vertices s t p := ⟨tag s t p a.1 a.2,tag_mem _ _ _ _ _⟩
  let pairs := o.prod BoxLP.boolOrder
  BoxLP.Order.ofList (pairs.items.map f) fun u => by
    obtain ⟨i,b,e⟩ := mem_vertices.mp u.property
    exact List.mem_map.mpr ⟨(i,b),pairs.full _,Subtype.ext e⟩

theorem order_size (s t : V) (p : Point V) (o : BoxLP.Order V) :
    (order s t p o).items.length ≤ 2 * Fintype.card V := by
  rw [BoxLP.Order.length,Fintype.card_coe]
  exact vertices_size s t p

/-- Adjacency can be decided by scanning the original arcs and four
copy pairs for each arc. -/
def Adj (x : Amount V) (f : V → Bool → Block V) (A B : Block V) : Prop :=
  ∃ (i j : V) (b c : Bool), 0 < x (i,j) ∧ f i b = A ∧ f j c = B

instance (x : Amount V) (f : V → Bool → Block V) : DecidableRel (Adj x f) := by
  intro A B
  unfold Adj
  infer_instance

def adjacent (x : Amount V) (f : V → Bool → Block V) (A B : Block V) : Bool :=
  decide (Adj x f A B)

theorem adjacent_iff {f : V → Bool → Block V} {A B : Block V} :
    adjacent x f A B = true ↔
      ∃ (i j : V) (b c : Bool), 0 < x (i,j) ∧ f i b = A ∧ f j c = B :=
  decide_eq_true_iff

theorem endpoints {A B : Block V} (h : Adj x (tag s t p) A B) :
    A ∈ vertices s t p ∧ B ∈ vertices s t p := by
  obtain ⟨i,j,b,d,_,rfl,rfl⟩ := h
  exact ⟨tag_mem _ _ _ _ _,tag_mem _ _ _ _ _⟩

end ATSP.Runtime.PathPack
