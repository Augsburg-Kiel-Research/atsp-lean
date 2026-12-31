/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.InitialTime
public import ATSP.Machine.RuntimeSets

/-! # Enumerating the level sets of the actual price point

The code uses the first square block of columns. Its entry at (v,t)
is the height of v in the family with representative t. Both levels and
shores are deduplicated by sorting their encodings.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1200000
@[expose] public section
namespace ATSP.Runtime.Pricing
open ATSP.Machine Prices Prices.Compact BoxLP Finset

def vertex (n : ℕ) : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
def number : ℚ ↪ ℚ := Function.Embedding.refl ℚ

def heights {n : ℕ} (p : Point (Fin n)) :=
  Flat.vector (fun e => p.height e.2 e.1)

theorem read_heights {n : ℕ} (p : Point (Fin n)) :
    (columns p).take (n*n) = heights p := by
  let r := (inferInstance : Order (Fin n × Fin n))
  let s := (inferInstance : Order (TariffLP.Triple (Fin n) ⊕ Fin n))
  have he : (colOrder n).items = r.items.map Sum.inl ++ s.items.map Sum.inr := rfl
  have hh : (heights p).length = n*n := by
    rw [heights,Flat.vector,List.length_map,Order.length,Fintype.card_prod,Fintype.card_fin]
  rw [columns,he,List.map_append,List.map_map,← hh]
  exact List.take_left

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {p : ∀ x, Point (Fin (n x))} {t v : ∀ x, Fin (n x)} {d : Ω → ℚ}

abbrev HasHeights (e : Ω → R) {n : Ω → ℕ} (p : ∀ x, Point (Fin (n x))) :=
  Runs e (fun x => (n x,heights (p x)))

abbrev HasVertices (e : Ω → R) {n : Ω → ℕ} (s : ∀ x, Finset (Fin (n x))) :=
  HasSet e (fun x => vertex (n x)) s

theorem vertices (h : Runs e n) : HasVertices e (fun x => (univ : Finset (Fin (n x)))) := by
  have hl : Scan e (fun x => List.finRange (n x)) (fun x => vertex (n x)) := by
    apply h.range.congr
    intro x
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [vertex]
  apply (hl.toSet (a := fun x => vertex (n x))).congr
  intro x
  apply congrArg (pack (vertex (n x)))
  ext
  simp

namespace HasHeights

theorem of_columns (hn : Runs e n) (hp : Runs e (fun x => columns (p x))) :
    HasHeights e p :=
  hn.pair ((hp.take (hn.times hn)).congr fun x => read_heights (p x))

theorem height (h : HasHeights e p) (ht : Runs e (fun x => (t x).val))
    (hv : Runs e (fun x => (v x).val)) :
    Runs e (fun x => (p x).height (t x) (v x)) :=
  (val_time h.fst h.snd hv ht).congr fun x =>
    val_vector (fun i => (p x).height i.2 i.1) (v x) (t x)

theorem family (h : HasHeights e p) (ht : Runs e (fun x => (t x).val)) :
    HasSet e (fun _ => number) (fun x => levels (p x) (t x)) := by
  unfold levels
  apply HasSet.insert _ (.const 0)
  refine (vertices h.fst).image (fun x => (p x).height (t x)) ?_
  exact height (e := setRead (fun x => (univ : Finset (Fin (n x)))) e (fun x => vertex (n x)))
    (p := fun u => p u.w) (t := fun u => t u.w) (v := fun u => u.item)
    h.capture ht.capture HasSet.item

theorem positive (h : HasHeights e p) (ht : Runs e (fun x => (t x).val)) :
    HasSet e (fun _ => number) (fun x => steps (p x) (t x)) := by
  refine (family h ht).filter (fun _ d => 0 < d) ?_
  exact (Runs.const 0).lt HasSet.item

theorem shore (h : HasHeights e p) (ht : Runs e (fun x => (t x).val))
    (hd : Runs e d) : HasVertices e (fun x => layer (p x) (t x) (d x)) := by
  refine (vertices h.fst).filter (fun x v => d x ≤ (p x).height (t x) v) ?_
  exact hd.capture.le (height (e := setRead (fun x => (univ : Finset (Fin (n x)))) e (fun x => vertex (n x)))
    (p := fun u => p u.w) (t := fun u => t u.w)
    (v := fun u => u.item) h.capture ht.capture HasSet.item)

theorem groups (h : HasHeights e p) (ht : Runs e (fun x => (t x).val)) :
    HasSet e (fun x => pack (vertex (n x)))
      (fun x => (steps (p x) (t x)).image (layer (p x) (t x))) := by
  refine (positive h ht).image (fun x => layer (p x) (t x)) ?_
  exact shore (e := setRead (fun x => steps (p x) (t x)) e (fun _ => number))
    (p := fun u => p u.w) (t := fun u => t u.w) (d := fun u => u.item)
    h.capture ht.capture HasSet.item

theorem candidates (h : HasHeights e p) :
    HasSet e (fun x => pack (vertex (n x))) (fun x => pool (p x)) := by
  refine (vertices h.fst).biUnion (fun x t => (steps (p x) t).image (layer (p x) t)) ?_
  exact groups (e := setRead (fun x => (univ : Finset (Fin (n x)))) e (fun x => vertex (n x)))
    (p := fun u => p u.w) (t := fun u => u.item) h.capture HasSet.item

end HasHeights
end ATSP.Runtime.Pricing
