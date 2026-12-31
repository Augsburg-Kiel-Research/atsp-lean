/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGraph

/-! # Searching the subdivided support and finding the next deletion block -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine BoxLP
open Finset Turing.MultiTapeTM
open Reach (step search run adj scc component mem cells block region locate opened)

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {a : ∀ x, Amount (V (n x))} {s u v : ∀ x, V (n x)}
    {D T S : ∀ x, Finset (V (n x))} {A : ∀ x, Finset (Finset (V (n x)))}

attribute [local instance 5000] Finset.decidableDforallFinset

theorem adj_time (ha : HasGraph e a) (hd : HasVertices e D)
    (hu : Runs e (fun x => vertex (n x) (u x))) (hv : Runs e (fun x => vertex (n x) (v x))) :
    Runs e (fun x => decide (adj (a x) (D x) (u x) (v x))) :=
  (hd.mem (i := u) hu).conj ((hd.mem (i := v) hv).conj
    ((Runs.const 0).lt (flow_time ha hu hv)))

abbrev directed {m : ℕ} (rev : Bool) (x : Amount (V m)) (D : Finset (V m))
    (i j : V m) :=
  if rev then adj x D j i else adj x D i j

theorem dir_time (rev : Bool) (ha : HasGraph e a) (hd : HasVertices e D)
    (hu : Runs e (fun x => vertex (n x) (u x))) (hv : Runs e (fun x => vertex (n x) (v x))) :
    Runs e (fun x => decide (directed rev (a x) (D x) (u x) (v x))) := by
  cases rev
  · simpa only [directed,Bool.false_eq_true,ite_false] using adj_time ha hd hu hv
  · simpa only [directed,ite_true] using adj_time ha hd hv hu

attribute [local instance 5000] Finset.decidableExistsAndFinsetCoe

theorem into_time (rev : Bool) (ha : HasGraph e a) (hd : HasVertices e D)
    (ht : HasVertices e T) (hv : Runs e (fun x => vertex (n x) (v x))) :
    Runs e (fun x => decide (∃ i ∈ T x, directed rev (a x) (D x) i (v x))) := by
  refine ht.existsMem (fun x i => directed rev (a x) (D x) i (v x)) ?_
  exact dir_time (e := setRead T e (fun x => vertex (n x)))
    (a := fun u => a u.w) (D := fun u => D u.w)
    (u := fun u => u.item) (v := fun u => v u.w) rev ha.capture hd.capture HasSet.item hv.capture

theorem expand_time (rev : Bool) (ha : HasGraph e a) (hd : HasVertices e D)
    (ht : HasVertices e T) :
    HasVertices e (fun x => step (directed rev (a x) (D x)) (T x)) := by
  refine ht.union ((vertices ha.fst).filter
    (fun x v => ∃ i ∈ T x, directed rev (a x) (D x) i v) ?_)
  exact into_time (e := setRead (fun x => (univ : Finset (V (n x)))) e (fun x => vertex (n x)))
    (a := fun u => a u.w) (D := fun u => D u.w)
    (T := fun u => T u.w) (v := fun u => u.item) rev ha.capture hd.capture ht.capture HasSet.item

theorem set_bits {m : ℕ} (S : Finset (V m)) :
    bits (pack (vertex m) S) ≤ (m+1) * (2*(m+1)+1) := by
  refine bits_map (l := ordered (vertex m) S) (f := vertex m) ?_ ?_
  · rw [ordered_length]
    exact (card_le_univ _).trans_eq (by simp [V])
  · intro j _
    rw [bits_nat]
    exact le_of_lt (by rw [← equiv_val]; exact (equiv m j).isLt)

theorem search_time (rev : Bool) (ha : HasGraph e a) (hd : HasVertices e D)
    (hs : Runs e (fun x => vertex (n x) (s x))) :
    HasVertices e (fun x => search (directed rev (a x) (D x)) (s x)) := by
  let f := fun x => run (directed rev (a x) (D x)) (s x)
  let state := fun x i => pack (vertex (n x)) (f x i)
  have init : Runs e (fun x => state x 0) := by
    have h₀ : HasVertices e (n := n) (fun _ => ∅) :=
      HasSet.empty (a := fun x => vertex (n x))
    exact h₀.insert (i := s) hs
  have next : Runs (iterInput e (fun x => n x+1) state) (fun u => state u.w (u.i+1)) :=
    expand_time (e := iterInput e (fun x => n x+1) state) (a := fun u => a u.w) (D := fun u => D u.w)
      (T := fun u => f u.w u.i) rev ha.outer hd.outer Runs.prev
  have hn : Runs e (fun x => n x+1) := ha.fst.plus (.const 1)
  have h := hn.bound
  have size := h.mul (((PolyBounded.const 2).mul h).add (.const 1))
  apply (hn.iter state init next size (fun _ _ _ => set_bits _)).congr
  intro x
  simp only [state,f,search,V,Fintype.card_option,Fintype.card_fin]

theorem scc_time (ha : HasGraph e a) (hd : HasVertices e D)
    (hs : Runs e (fun x => vertex (n x) (s x))) :
    HasVertices e (fun x => scc (a x) (D x) (s x)) := by
  apply ((search_time false ha hd hs).inter (search_time true ha hd hs)).congr
  intro x
  apply congrArg (pack (vertex (n x)))
  ext i
  simp only [scc,component,mem_inter,mem]
  rfl

theorem disjoint_time (hd : HasVertices e D) (hs : HasVertices e S) :
    Runs e (fun x => decide (Disjoint (D x) (S x))) := by
  apply ((hd.inter hs).eq HasSet.empty).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Finset.disjoint_iff_inter_eq_empty]

theorem agrees_time (hd : HasVertices e D) (hs : HasVertices e S)
    (hu : Runs e (fun x => vertex (n x) (u x))) (hi : Runs e (fun x => vertex (n x) (s x))) :
    Runs e (fun x => decide (¬Disjoint (D x) (S x) → (u x ∈ D x ↔ s x ∈ D x))) := by
  apply (disjoint_time hd hs).compl.imp
  apply ((hd.mem (i := u) hu).equal (hd.mem (i := s) hi)).congr
  intro x
  simp

theorem same_time (ha : HasFamily e A) (hs : HasVertices e S)
    (hu : Runs e (fun x => vertex (n x) (u x))) (hi : Runs e (fun x => vertex (n x) (s x))) :
    Runs e (fun x => decide (∀ R ∈ A x, ¬Disjoint R (S x) → (u x ∈ R ↔ s x ∈ R))) := by
  refine ha.forallMem (fun x R => ¬Disjoint R (S x) → (u x ∈ R ↔ s x ∈ R)) ?_
  exact agrees_time (e := setRead A e (fun x => pack (vertex (n x))))
    (D := fun v => v.item) (S := fun v => S v.w) (u := fun v => u v.w) (s := fun v => s v.w)
    HasSet.item hs.capture hu.capture hi.capture

theorem cells_time (hn : Runs e n) (ha : HasFamily e A) (hs : HasVertices e S)
    (hi : Runs e (fun x => vertex (n x) (s x))) :
    HasVertices e (fun x => cells (A x) (S x) (s x)) := by
  refine ((vertices hn).diff hs).filter
    (fun x u => ∀ R ∈ A x, ¬Disjoint R (S x) → (u ∈ R ↔ s x ∈ R)) ?_
  exact same_time (e := setRead (fun x => univ \ S x) e (fun x => vertex (n x)))
    (A := fun v => A v.w) (S := fun v => S v.w) (u := fun v => v.item) (s := fun v => s v.w)
    ha.capture hs.capture HasSet.item hi.capture

theorem block_time (hx : HasGraph e a) (ha : HasFamily e A) (hs : HasVertices e S)
    (hi : Runs e (fun x => vertex (n x) (s x))) :
    HasVertices e (fun x => block (a x) (A x) (S x) (s x)) :=
  scc_time hx (cells_time hx.fst ha hs hi) hi

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {a : ∀ x, Amount (V (n x))} {s : ∀ x, V (n x)}
    {S T W : ∀ x, Finset (V (n x))} {A : ∀ x, Finset (Finset (V (n x)))}
    {L : ∀ x, List (V (n x))}

theorem opened_time (hn : Runs e n) (ha : HasFamily e A) (hs : HasVertices e S) :
    HasFamily e (fun x => opened (A x) (S x)) := by
  refine HasSet.insert (i := fun _ => univ)
    (ha.filter (fun x U => ¬Disjoint U (S x)) ?_) (vertices hn)
  exact (disjoint_time (e := setRead A e (fun x => pack (vertex (n x))))
    (D := fun v => v.item) (S := fun v => S v.w) HasSet.item hs.capture).compl

theorem covers_time (ha : HasFamily e A) (ht : HasVertices e T)
    (hi : Runs e (fun x => vertex (n x) (s x))) :
    Runs e (fun x => decide (∀ R ∈ A x, T x ⊆ R → s x ∈ R)) := by
  refine ha.forallMem (fun x R => T x ⊆ R → s x ∈ R) ?_
  have h : HasVertices (setRead A e (fun x => pack (vertex (n x)))) (fun u => u.item) :=
    HasSet.item
  have t : HasVertices (setRead A e (fun x => pack (vertex (n x)))) (fun u => T u.w) := ht.capture
  exact (t.subset h).imp (h.mem (i := fun v => s v.w) hi.capture)

theorem region_time (hn : Runs e n) (ha : HasFamily e A) (hs : HasVertices e S)
    (ht : HasVertices e T) :
    HasVertices e (fun x => region (A x) (S x) (T x)) := by
  refine (vertices hn).filter (fun x i => ∀ R ∈ opened (A x) (S x), T x ⊆ R → i ∈ R) ?_
  exact covers_time (e := setRead (fun x => (univ : Finset (V (n x)))) e (fun x => vertex (n x)))
    (A := fun v => opened (A v.w) (S v.w)) (T := fun v => T v.w) (s := fun v => v.item)
    (opened_time hn ha hs).capture ht.capture HasSet.item

theorem first_vertex_time (hl : HasOrder e L) (hs : HasVertices e S)
    (he : ∀ x, (L x).find? (fun v => decide (v ∉ S x)) = some (s x)) :
    Runs e (fun x => vertex (n x) (s x)) := by
  have hh : Scan e (fun x => (L x).filter (fun v => decide (v ∉ S x)))
      (fun x => vertex (n x)) := by
    refine hl.filter (fun x v => decide (v ∉ S x)) ?_
    have t : HasVertices (ATSP.Machine.read L e (fun x => vertex (n x))) (fun u => S u.w) := hs.capture
    exact (t.mem (i := fun u => u.item) (Runs.item _ _ _)).compl
  apply (Runs.headD hh (.const 0)).congr
  intro x
  have h := he x
  rw [← List.head?_filter] at h
  dsimp only
  generalize (L x).filter (fun v => decide (v ∉ S x)) = l at h ⊢
  cases l with
  | nil => contradiction
  | cons y l =>
    have hy : y = s x := Option.some.inj h
    subst y
    rfl

theorem locate_time (hx : HasGraph e a) (ha : HasFamily e A) (hs : HasVertices e S)
    (hl : HasOrder e L) (he : ∀ x, locate (L x) (a x) (A x) (S x) = some (T x,W x)) :
    HasVertices e T ∧ HasVertices e W := by
  have h (x : Ω) : ∃ i, (L x).find? (fun v => decide (v ∉ S x)) = some i ∧
      block (a x) (A x) (S x) i = T x ∧ region (A x) (S x) (T x) = W x := by
    have hu := he x
    unfold locate at hu
    cases h₁ : (L x).find? (fun v => decide (v ∉ S x)) with
    | none => rw [h₁] at hu; contradiction
    | some i =>
      rw [h₁,Option.map_some] at hu
      obtain ⟨hb,hr⟩ := Prod.mk.inj (Option.some.inj hu)
      exact ⟨i,rfl,hb,hb ▸ hr⟩
  choose i fi bi ri using h
  have ht : HasVertices e T := (block_time hx ha hs (first_vertex_time hl hs fi)).congr fun x =>
    congrArg (pack (vertex (n x))) (bi x)
  exact ⟨ht,(region_time hx.fst ha hs ht).congr fun x => congrArg (pack (vertex (n x))) (ri x)⟩

end ATSP.Runtime.OptionTape
