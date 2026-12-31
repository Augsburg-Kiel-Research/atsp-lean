/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.DPRecords

/-! # Generating the ordered path profiles in polynomial time at fixed width -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.DP
open ATSP.Reduction ATSP.Machine

variable {Ω : Type*} {R A : Type} [Code R] [Code A] {e : Ω → R} {n : Ω → ℕ}

/-- The bound may depend on the fixed approximation parameters. The input
chooses the actual width. Every branch is a total polynomial-time program. -/
theorem dispatch (hn : Runs e n) (f : Ω → ℕ → A) (hf : ∀ i, Runs e (fun x => f x i))
    {b : ℕ} (hb : ∀ x, n x ≤ b) : Runs e (fun x => f x (n x)) := by
  suffices hh : ∀ k, Runs e (fun x => f x (min (n x) k)) from
    (hh b).congr fun x => by rw [min_eq_left (hb x)]
  intro k
  induction k with
  | zero => exact (hf 0).congr fun _ => by simp
  | succ k ih =>
    apply (((Runs.const (k+1)).leN hn).branch (hf (k+1)) ih).congr
    intro x
    split
    · congr 1; omega
    · congr 1; omega

theorem tuples_map {V W : Type} (f : V → W) (l : List V) (b : ℕ) :
    (tuples l b).map (List.map f) = tuples (l.map f) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [tuples,List.map_cons,List.map_nil,List.map_flatMap,List.flatMap_map,
      ← ih,List.map_map,Function.comp_def]

theorem tuples_fixed {l : Ω → List A} (hl : Runs e l) (b : ℕ) :
    Runs e (fun x => tuples (l x) b) := by
  induction b with
  | zero => exact .const [[]]
  | succ b ih =>
    apply (Runs.const []).cons
    refine hl.selectMany (fun x i => (tuples (l x) b).map (i::·)) ?_
    have hi := Runs.item l e (fun _ z => z)
    have ht : Runs (read l e (fun _ z => z)) (fun u => tuples (l u.w) b) := ih.capture
    exact ht.select (fun u t => u.item::t) (hi.capture.cons Runs.slot)

variable {l : ∀ x, List (Fin (n x))} {b : Ω → ℕ} {B : ℕ}

theorem slices_time (hl : Runs e (fun x => (l x).map Fin.val)) :
    Scan e (fun x => slices (l x)) (fun _ => List.map Fin.val) := by
  have hh : Scan e l (fun _ i => i.val) := hl
  have hr := (Scan.count hh |>.plus (.const 1)).range
  let r := fun x => List.range ((l x).length + 1)
  refine hr.records.bind (fun x i => (r x).map fun j => ((l x).drop i).take j)
    (fun _ => List.map Fin.val) ?_
  have hi := Runs.item r e (fun _ z => z)
  have ht : Runs (read r e (fun _ z => z)) (fun u => r u.w) := hr.capture
  have hd : Scan (read r e (fun _ z => z)) (fun u => (l u.w).drop u.item)
      (fun _ i => i.val) := Scan.drop (l := fun u => l u.w) (a := fun _ i => i.val)
        hl.capture hi
  refine ht.records.mapTo (fun u j => ((l u.w).drop u.item).take j)
    (fun _ => List.map Fin.val) ?_
  exact (Runs.take (Runs.capture hd) Runs.slot).congr fun _ => List.map_take.symm

theorem pairs_time (hl : Runs e (fun x => (l x).map Fin.val)) :
    Scan e (fun x => pairs (l x)) (fun _ => port) := by
  have hh : Scan e l (fun _ i => i.val) := hl
  refine hh.bind (fun x i => (l x).map (i,·)) (fun _ => port) ?_
  have hi := Runs.item l e (fun _ z => z.val)
  have ht : Scan (read l e (fun _ z => z.val)) (fun u => l u.w) (fun _ z => z.val) :=
    hl.capture
  exact ht.mapTo (fun u j => (u.item,j)) (fun _ => port)
    (hi.capture.pair (Runs.item _ _ _))

theorem states_time (hl : Runs e (fun x => (l x).map Fin.val))
    (hb : Runs e b) (hB : ∀ x, b x ≤ B) :
    Scan e (fun x => states (l x) (b x)) (fun _ => key) := by
  let sets := fun x => tuples (slices (l x)) (b x)
  let ends := fun x => tuples (pairs (l x)) (b x)
  have hs : Scan e sets (fun _ => List.map (List.map Fin.val)) :=
    (dispatch hb (fun x d => tuples ((slices (l x)).map (List.map Fin.val)) d)
      (tuples_fixed (slices_time hl)) hB).congr fun _ => (tuples_map _ _ _).symm
  have ht : Scan e ends (fun _ => List.map port) :=
    (dispatch hb (fun x d => tuples ((pairs (l x)).map port) d)
      (tuples_fixed (pairs_time hl)) hB).congr fun _ => (tuples_map _ _ _).symm
  refine hs.bind (fun x xs => (ends x).map (xs.flatten.toFinset,·)) (fun _ => key) ?_
  let input := read sets e (fun _ => List.map (List.map Fin.val))
  have hi : Scan input (fun u => u.item.flatten) (fun _ i => i.val) :=
    (Runs.item sets e (fun _ => List.map (List.map Fin.val))).join.congr
      fun _ => List.map_flatten.symm
  have hg := hi.toSet (a := fun u : Cursor sets => label (n u.w))
  have hv : Scan input (fun u => ends u.w) (fun _ => List.map port) := Runs.capture ht
  exact hv.mapTo (fun u p => (u.item.flatten.toFinset,p)) (fun _ => key)
    (hg.capture.pair (Runs.item _ _ _))

end ATSP.Runtime.DP
