/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeBoundary

/-! # Uniform evaluation on indexed lists of records

The query rule lets a subroutine use the same polynomial algorithm on
a new list, set or iteration cursor, including cursors with extra data.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Finset

variable {Ω : Type} {R A B : Type} [Code R] [Code A] [Code B] {e : Ω → R}
    {I : Ω → Type} {L : ∀ u, List (I u)} {a : ∀ u, I u → A} {f : ∀ u, I u → B}

/-- Evaluate one field at any supplied record of this family. -/
structure Query (e : Ω → R) {I : Ω → Type} (a : ∀ u, I u → A) (f : ∀ u, I u → B) : Prop where
  run : ∀ {Γ S : Type} [Code S] {g : Γ → S} (p : Γ → Ω) (i : ∀ y, I (p y)),
    Runs g (fun y => e (p y)) → Runs g (fun y => a (p y) (i y)) →
      Runs g (fun y => f (p y) (i y))

theorem Query.get (h : Query e a f) {i : ∀ u, I u} (hi : Runs e (fun u => a u (i u))) :
    Runs e (fun u => f u (i u)) := h.run id i (Runs.input _) hi

theorem Query.base (h : Query e a f) {Γ S : Type} [Code S] {g : Γ → S}
    (p : Γ → Ω) (he : Runs g (fun y => e (p y))) :
    Query g (fun y => a (p y)) (fun y => f (p y)) := by
  constructor
  intro Δ T _ t q j hg hj
  exact h.run (p ∘ q) j (he.base (p := q) hg) hj

theorem Query.item (h : Query e a f) (L : ∀ u, List (I u)) :
    Runs (read L e a) (fun u => f u.w u.item) :=
  h.run Cursor.w (fun u => u.item) (Runs.input _).fst (Runs.item _ _ _)

theorem Query.capture (h : Query e a f) {J : Ω → Type} {C : Type} [Code C]
    (M : ∀ u, List (J u)) (b : ∀ u, J u → C) :
    Query (read M e b) (fun u => a u.w) (fun u => f u.w) :=
  h.base Cursor.w (Runs.input _).fst

variable {q : ∀ u, I u → ℚ}

theorem maximize_time [Inhabited A] (hl : Scan e L a) (hq : Query e a q)
    (full : ∀ u i, i ∈ L u) (ne : ∀ u, Nonempty (I u)) :
    Runs e (fun u => a u (Return.maximize (full u) (ne u) (q u))) := by
  apply ((hl.maxRecord (fun u i => - -q u i) (hq.item L).neg.neg).getD (.const default)).congr
  intro u
  rw [EulerPaths.minimum]
  have h : some (Return.maximize (full u) (ne u) (q u)) =
      Paths.choose (fun i => -q u i) (L u) := Option.some_get _
  rw [← h]
  rfl

variable [DecidableEq A] [∀ u, DecidableEq (I u)]

theorem sum_time (hl : Scan e L a) (inj : ∀ u, Function.Injective (a u)) (hq : Query e a q) :
    Runs e (fun u => ∑ i ∈ (L u).toFinset, q u i) := by
  let g : ∀ u, I u ↪ A := fun u => ⟨a u,inj u⟩
  have hh : HasSet e g (fun u => (L u).toFinset) := Scan.toSet (a := g) hl
  exact hh.sum q (hq.item _)

theorem measure_time {p : ∀ u, I u → Prop} [∀ u, DecidablePred (p u)]
    (hl : Scan e L a) (inj : ∀ u, Function.Injective (a u)) (hq : Query e a q)
    (hp : Query e a (fun u i => decide (p u i))) :
    Runs e (fun u => Return.measure (L u) (q u) (p u)) := by
  refine sum_time (q := fun u i => if p u i then q u i else 0) hl inj ?_
  constructor
  intro Γ S _ g r i hg hi
  exact (hp.run r i hg hi).branch (hq.run r i hg hi) (.const 0)

end ATSP.Runtime.ReturnTime
