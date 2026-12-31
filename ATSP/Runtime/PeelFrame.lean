/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PeelBits

/-! # Forward iteration of the supply decomposition -/

set_option maxHeartbeats 850000
@[expose] public section
namespace ATSP.Runtime.Decompose
open ATSP.Local

structure Frame (V : Type) where
  f : Amount V
  m : ℚ
  rows : Rows V

variable {V : Type} [DecidableEq V] [Fintype V] (L : List V) (T : Finset V) (v : V)

def add (z : Frame V) (p : Piece V) : Frame V :=
  let a := bottleneck z.f p z.m
  ⟨z.f - a • p.arcs,z.m-a,z.rows ++ [(p,a)]⟩

def advance (z : Frame V) : Frame V :=
  if 0 < z.m then
    match pick L z.f T v with
    | none => z
    | some p => add z p
  else z

def frames (z : Frame V) : ℕ → Frame V
  | 0 => z
  | k+1 => advance L T v (frames z k)

theorem frames_congr (z : Frame V) (k : ℕ) :
    frames L T v z (k+1) = frames L T v (advance L T v z) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [frames,ih,← frames]

theorem frames_eq (z : Frame V) (k : ℕ) :
    (frames L T v z k).rows = z.rows ++ peel L T v k z.f z.m := by
  induction k generalizing z with
  | zero => simp [frames,peel]
  | succ k ih =>
    rw [frames_congr,ih,advance,peel]
    by_cases h : 0 < z.m
    · simp only [ite_eq_left h]
      cases he : pick L z.f T v with
      | none => cases k <;> simp [peel,h,he]
      | some p => simp [add]
    · cases k <;> simp [peel,h]

def initial (f : Amount V) : Frame V := ⟨f,1,[]⟩

def fuel (n : ℕ) := n*n+1

theorem final_rows (f : Amount V) :
    (frames L T v (initial f) (fuel (Fintype.card V))).rows = run L f T v 1 := by
  rw [frames_eq]
  rfl

structure Sized (D k j : ℕ) (z : Frame V) : Prop where
  small : Small D k z.f z.m
  length : z.rows.length ≤ j
  saved : ∀ a ∈ z.rows, (a.1.start :: a.1.tail).Nodup ∧ Scale D k a.2

variable {f : Amount V} {D k j : ℕ} {z : Frame V}

omit [DecidableEq V] [Fintype V] in
theorem Sized.skip (s : Sized D k j z) : Sized D (k+1) (j+1) z :=
  ⟨s.small.grow (Nat.le_succ k),s.length.trans (Nat.le_succ j),
    fun a h => ⟨(s.saved a h).1,(s.saved a h).2.mono (Nat.le_succ k)⟩⟩

theorem Sized.added (s : Sized D k j z) {p : Piece V}
    (hp : (p.start :: p.tail).Nodup) : Sized D (k+1) (j+1) (add z p) := by
  refine ⟨s.small.next hp,?_,?_⟩
  · simp [add,s.length]
  intro a ha
  rcases List.mem_append.mp ha with hu|hu
  · exact s.skip.saved a hu
  rw [List.mem_singleton.mp hu]
  exact ⟨hp,(s.small.chosen hp).mono (Nat.le_succ k)⟩

theorem frames_size (h : Small D k f 1) (j : ℕ) :
    Sized D (k+j) j (frames L T v (initial f) j) := by
  induction j with
  | zero => exact ⟨h,le_rfl,by simp [initial,frames]⟩
  | succ j ih =>
    rw [frames,advance]
    split
    · split
      · exact ih.skip
      · next _ he => exact ih.added (simple he)
    · exact ih.skip

end ATSP.Runtime.Decompose
