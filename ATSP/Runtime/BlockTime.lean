/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Block
public import ATSP.Runtime.ReachTime
public import ATSP.Runtime.LevelPrices

/-! # Constructing the next deletion block from the two LP tables -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
namespace ATSP.Runtime.Reach
open ATSP.Machine Pricing Finset Prices Prices.Compact
attribute [local instance 5000] Finset.decidableDforallFinset

abbrev HasFamily {Ω : Type*} {R : Type} [Code R] (e : Ω → R)
    {n : Ω → ℕ} (A : ∀ x, Finset (Finset (Fin (n x)))) :=
  HasSet e (fun x => pack (vertex (n x))) A

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {p : ∀ x, Point (Fin (n x))} {a : ∀ x, Amount (Fin (n x))}
    {s u : ∀ x, Fin (n x)} {D B S : ∀ x, Finset (Fin (n x))}
    {A : ∀ x, Finset (Finset (Fin (n x)))}

theorem active_time (hp : HasHeights e p) (hb : HasVertices e B) :
    HasFamily e (fun x => active (p x) (B x)) := by
  have h : HasFamily e (fun x => (Sparse.valid (p x) (B x)).filter fun U => 0 < rate (p x) U) := by
    refine (hp.valid hb).filter (fun x U => 0 < rate (p x) U) ?_
    exact (Runs.const 0).lt (HasHeights.value
      (e := setRead (fun x => Sparse.valid (p x) (B x)) e (fun x => pack (vertex (n x))))
      (p := fun u => p u.w) (S := fun u => u.item) hp.capture HasSet.item)
  apply h.congr
  intro x
  apply congrArg (pack (pack (vertex (n x))))
  ext U
  rw [mem_filter,(active_spec _ _).2]
  constructor
  · rintro ⟨hl,hy⟩
    exact ⟨⟨U,(mem_filter.mp hl).2⟩,rfl,hy⟩
  · rintro ⟨U,rfl,hy⟩
    exact ⟨mem_filter.mpr ⟨priced_mem hy.ne',U.property⟩,hy⟩

theorem disjoint_time (hd : HasVertices e D) (hs : HasVertices e S) :
    Runs e (fun x => decide (Disjoint (D x) (S x))) := by
  apply ((hd.inter hs).eq HasSet.empty).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Finset.disjoint_iff_inter_eq_empty]

theorem agrees_time (hd : HasVertices e D) (hs : HasVertices e S)
    (hu : Runs e (fun x => (u x).val)) (hi : Runs e (fun x => (s x).val)) :
    Runs e (fun x => decide (¬Disjoint (D x) (S x) → (u x ∈ D x ↔ s x ∈ D x))) := by
  apply (disjoint_time hd hs).compl.imp
  apply ((hd.mem (i := u) hu).equal (hd.mem (i := s) hi)).congr
  intro x
  simp

theorem same_time (ha : HasFamily e A) (hs : HasVertices e S)
    (hu : Runs e (fun x => (u x).val)) (hi : Runs e (fun x => (s x).val)) :
    Runs e (fun x => decide (∀ R ∈ A x, ¬Disjoint R (S x) → (u x ∈ R ↔ s x ∈ R))) := by
  refine ha.forallMem (fun x R => ¬Disjoint R (S x) → (u x ∈ R ↔ s x ∈ R)) ?_
  exact agrees_time (e := setRead A e (fun x => pack (vertex (n x))))
    (D := fun v => v.item) (S := fun v => S v.w) (u := fun v => u v.w) (s := fun v => s v.w)
    HasSet.item hs.capture hu.capture hi.capture

theorem cells_time (hn : Runs e n) (ha : HasFamily e A) (hs : HasVertices e S)
    (hi : Runs e (fun x => (s x).val)) :
    HasVertices e (fun x => cells (A x) (S x) (s x)) := by
  refine ((vertices hn).diff hs).filter
    (fun x u => ∀ R ∈ A x, ¬Disjoint R (S x) → (u ∈ R ↔ s x ∈ R)) ?_
  exact same_time (e := setRead (fun x => univ \ S x) e (fun x => vertex (n x)))
    (A := fun v => A v.w) (S := fun v => S v.w) (u := fun v => v.item) (s := fun v => s v.w)
    ha.capture hs.capture HasSet.item hi.capture

theorem block_time (hx : HasGraph e a) (ha : HasFamily e A) (hs : HasVertices e S)
    (hi : Runs e (fun x => (s x).val)) :
    HasVertices e (fun x => block (a x) (A x) (S x) (s x)) :=
  scc_time hx (cells_time hx.fst ha hs hi) hi

end ATSP.Runtime.Reach
