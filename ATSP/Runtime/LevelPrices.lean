/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.LevelTime
public import ATSP.Runtime.Sparse

/-! # Attaching exact prices to the distinct valid shores -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Pricing
open ATSP.Machine Prices Prices.Compact Network.Portions Finset

private theorem fold_upper (l : List ℚ) (a b : ℚ) :
    l.foldl max a ≤ b ↔ a ≤ b ∧ ∀ x ∈ l, x ≤ b := by
  induction l generalizing a with
  | nil => simp
  | cons v l ih =>
    simp only [List.foldl_cons,ih,max_le_iff,List.forall_mem_cons,and_assoc]

theorem prev_eq (C : Finset ℚ) (d : ℚ) :
    (pack number (lower C d)).foldl max 0 = prev C d := by
  have hm (r : ℚ) : r ∈ pack number (lower C d) ↔ r ∈ lower C d :=
    packed_mem number _ r
  apply le_antisymm
  · exact (fold_upper _ _ _).mpr ⟨prev_nn C d,fun r h => le_max' _ _ ((hm r).mp h)⟩
  · apply max'_le
    exact fun r h => ((fold_upper _ _ _).mp le_rfl).2 r ((hm r).mpr h)

def rate {V : Type} [Fintype V] [DecidableEq V] (p : Point V) (S : Finset V) : ℚ :=
  ∑ t, ∑ d ∈ steps p t, if layer p t d = S then delta (levels p t) d else 0

def ledger {n : ℕ} (p : Point (Fin n)) (B : Finset (Fin n)) : List (List ℕ × ℚ) :=
  (ordered (pack (vertex n)) (Sparse.valid p B)).map fun S =>
    (pack (vertex n) S, rate p S)

theorem ledger_iff {n : ℕ} (p : Point (Fin n)) (B S : Finset (Fin n)) (y : ℚ) :
    (pack (vertex n) S,y) ∈ ledger p B ↔ S ∈ Sparse.valid p B ∧ rate p S = y := by
  simp [ledger]

theorem ledger_length {n : ℕ} (p : Point (Fin n)) (B : Finset (Fin n)) :
    (ledger p B).length ≤ n^2 := by
  rw [ledger,List.length_map,ordered_length]
  have h := pool_le p
  rw [Fintype.card_fin] at h
  exact (card_le_card (filter_subset _ _)).trans h

theorem ledger_complete {n : ℕ} (p : Point (Fin n)) {B : Finset (Fin n)} (D : Shore B)
    (h : prices p B D ≠ 0) : (pack (vertex n) D.val,prices p B D) ∈ ledger p B :=
  (ledger_iff _ _ _ _).mpr ⟨mem_filter.mpr ⟨priced_mem h,D.property⟩,rfl⟩

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {p : ∀ x, Point (Fin (n x))} {t v : ∀ x, Fin (n x)} {d : Ω → ℚ}
    {S B : ∀ x, Finset (Fin (n x))}

theorem delta_time {C : Ω → Finset ℚ} (h : HasSet e (fun _ => number) C)
    (hd : Runs e d) : Runs e (fun x => delta (C x) (d x)) := by
  have hl : HasSet e (fun _ => number) (fun x => lower (C x) (d x)) := by
    refine HasSet.insert (i := fun _ => 0) (h.filter (fun x y => y < d x) ?_) (.const 0)
    exact Runs.lt (Runs.item _ _ _) hd.capture
  have hp := (hl.foldMax (.const 0)).congr (fun x => prev_eq (C x) (d x))
  exact (Runs.const 0).max (hd.sub hp)

namespace HasHeights

theorem portion (h : HasHeights e p) (ht : Runs e (fun x => (t x).val))
    (hs : HasVertices e S) (hd : Runs e d) :
    Runs e (fun x => if layer (p x) (t x) (d x) = S x then
      delta (levels (p x) (t x)) (d x) else 0) :=
  ((h.shore ht hd).eq hs).branch (delta_time (h.family ht) hd) (.const 0)

theorem contribution (h : HasHeights e p) (ht : Runs e (fun x => (t x).val))
    (hs : HasVertices e S) :
    Runs e (fun x => ∑ y ∈ steps (p x) (t x), if layer (p x) (t x) y = S x
      then delta (levels (p x) (t x)) y else 0) := by
  refine (h.positive ht).sum (fun x y => if layer (p x) (t x) y = S x
    then delta (levels (p x) (t x)) y else 0) ?_
  exact portion (e := setRead (fun x => steps (p x) (t x)) e (fun _ => number))
    (p := fun u => p u.w) (t := fun u => t u.w)
    (S := fun u => S u.w) (d := fun u => u.item) h.capture ht.capture hs.capture HasSet.item

theorem value (h : HasHeights e p) (hs : HasVertices e S) :
    Runs e (fun x => rate (p x) (S x)) := by
  refine (vertices h.fst).sum (fun x t => ∑ y ∈ steps (p x) t,
    if layer (p x) t y = S x then delta (levels (p x) t) y else 0) ?_
  exact contribution (e := setRead (fun x => (univ : Finset (Fin (n x)))) e (fun x => vertex (n x)))
    (p := fun u => p u.w) (t := fun u => u.item)
    (S := fun u => S u.w) h.capture HasSet.item hs.capture

theorem usable (hs : HasVertices e S) (hb : HasVertices e B) :
    Runs e (fun x => decide ((S x).Nonempty ∧ Disjoint (S x) (B x))) := by
  have hn := (Runs.const 0).ltN hs.card
  have he := (hs.inter hb).eq HasSet.empty
  apply (hn.conj he).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Finset.card_pos,Finset.disjoint_iff_inter_eq_empty]

theorem valid (h : HasHeights e p) (hb : HasVertices e B) :
    HasSet e (fun x => pack (vertex (n x))) (fun x => Sparse.valid (p x) (B x)) := by
  refine h.candidates.filter (fun x S => S.Nonempty ∧ Disjoint S (B x)) ?_
  exact usable (e := setRead (fun x => pool (p x)) e (fun x => pack (vertex (n x))))
    (S := fun u => u.item) (B := fun u => B u.w) HasSet.item hb.capture

theorem list (h : HasHeights e p) (hb : HasVertices e B) :
    Runs e (fun x => ledger (p x) (B x)) := by
  refine (h.valid hb).scan.map (fun x S => (pack (vertex (n x)) S, rate (p x) S)) ?_
  exact (Runs.item _ _ _).pair (value
    (e := setRead (fun x => Sparse.valid (p x) (B x)) e (fun x => pack (vertex (n x))))
    (p := fun u => p u.w) (S := fun u => u.item)
    h.capture HasSet.item)

end HasHeights
end ATSP.Runtime.Pricing
