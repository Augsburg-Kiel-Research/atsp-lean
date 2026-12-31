/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Join

/-! # The complete test list for a pivot in one direction -/

@[expose] public section
namespace ATSP.Runtime.Pivot
open Finset ATSP.Path Scale.Ports Certificate.Tour Rank Local
open Process (Walk)

variable {V : Type} [DecidableEq V] [Fintype V] {T : Finset V} {x : Amount V}
    {A : Finset (Finset V)} {Y : A → ℚ} {v : T} {P Q : Bundle V}
    {d : T → T → ℚ} {a : Arms}

def direction (L : List V) (As : List (Finset V)) (x : Amount V)
    (vs : List T) (v : T) (Y : A → ℚ) (d : T → T → ℚ) (P Q : Bundle V) :
    List (Walk V) :=
  let l := segments vs L As x v d P
  let r := segments vs L As (rev x) v (fun i j => d j i) Q
  ((l.product r).map fun z => link z.1 z.2) ++
    ((r.product vs).map fun z => extra L As x v Y z.1 z.2)

theorem prod_length {I J : Type} (l : List I) (r : List J) :
    (l.product r).length = l.length * r.length := List.length_product l r

variable (b : Board x T A)

theorem direction_size (Y : A → ℚ) (d : T → T → ℚ) (hp : Valid x T v.val A P)
    (hq : Valid (rev x) T v.val A Q) :
    (direction b.L b.shores x b.order v Y d P Q).length ≤ count (Fintype.card V) T.card := by
  simp only [direction,List.length_append,List.length_map,prod_length,segments_size]
  have lp := Nat.add_le_add_right hp.size 1
  have lq := Nat.add_le_add_right hq.size 1
  exact Nat.add_le_add (Nat.mul_le_mul lp lq) (Nat.mul_le_mul lq b.size)

theorem direction_spec (l : Side x T v.val Y P a.a a.F) (r : Side (rev x) T v.val Y Q a.b a.J)
    (hl : Board.contains (b.arms d l.valid) l)
    (hr : Board.contains (b.swap.arms (fun i j => d j i) r.valid) r)
    (he : ∀ R ∈ A, R.Nonempty) (hy : ∀ R, 0 ≤ Y R)
    (pair : ∀ R ∈ A, v.val ∉ R → P.visit R + Q.visit R ≤ 1)
    (portion : Portions P l.D a.F a.C)
    (bad : ∀ w ∈ direction b.L b.shores x b.order v Y d P Q, Low x T Y a.xi w) :
    Table.PivotValid a := by
  refine Table.pivot_valid_of_prices (hypotheses l r b.hs he hy pair portion ?_ ?_)
  · intro s l' hs t m ht
    obtain ⟨il,pl⟩ := member hl hs
    obtain ⟨ir,pr⟩ := member hr ht
    apply low_link pl.route pr.route
    apply bad
    exact List.mem_append_left _ (List.mem_map.mpr
      ⟨((s,l'),(t,m)),List.mem_product.mpr ⟨il,ir⟩,rfl⟩)
  · intro t m ht
    obtain ⟨ir,pr⟩ := member hr ht
    refine tested b hy pr fun i hi => bad _ ?_
    exact List.mem_append_right _ (List.mem_map.mpr
      ⟨((t,m),i),List.mem_product.mpr ⟨ir,hi⟩,rfl⟩)

end ATSP.Runtime.Pivot
