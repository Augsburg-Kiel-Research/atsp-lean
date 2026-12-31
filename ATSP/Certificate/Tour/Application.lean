/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Replay.All
public import ATSP.Certificate.Tour.ConditionalReturn

/-!
# The independent proof of Proposition 2 and its use in Lemma 5

The exact scale and price theorems are combined with the checked
multiplier data for every threshold case. The last two theorems use
the resulting exclusion directly on the selected row.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Table.Replay

open ATSP.Rank ATSP.Scale

structure NumericalProof : Prop where
  length : Scales.rows.length = 279
  scales : Scales.Valid 0 2 0 Scales.rows
  first : ∀ w ws, Scales.rows = w::ws → 4 - Scales.fraction w.l ≤ 717/200
  count : pivots.length = 49
  prices : ∀ w ∈ pivots, ∀ (p q : ℚ) (i j : ℤ),
    0 ≤ p → 0 ≤ q → p + q ≤ 1 → (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
    0 ≤ w.row.price p q i j
  exclusions : ∀ s ∈ Scales.rows, Excluded s

theorem proposition_two : NumericalProof :=
  ⟨Scales.rows_length,Scales.rows_valid,Scales.first_atom,by decide +kernel,
    fun w _ _ _ _ _ hp hq hpq hi hj => Pivot.price_nonneg w.verified hp hq hpq hi hj,
    all_excluded⟩

variable {V I O : Type*} [DecidableEq V] [Fintype V] [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] {T : Finset V} {flow : Amount V}
    {A : Finset (Finset V)} {Y : A → ℚ} {S : Finset ℝ} {s : Scales.Row}
    {G : Geometry T}

/-- Lemma 5 at any row of the checked schedule. -/
theorem walk_for_selected {L : Labels I T s} {R : Labels O T s} {p : ℚ}
    (input : Local.Labels flow T L.loc L.total)
    (output : Local.Labels (rev flow) T R.loc R.total) (inst : Local.Instance flow T Y G.length)
    (hs : s ∈ Scales.rows) (hp : offset < p) (hl : p ≤ rate s.l) :
    ∃ M : Model L R G, ∃ C : Finset (Local.Candidate flow T),
      C.card ≤ Local.budget (Fintype.card V) T.card ∧
      ∃ H ∈ C, H.Good Y (M.envelope p) p :=
  middle_walk_exists input output inst (all_excluded s hs) hs hp hl

theorem gate_for_selected {L : Capacities I T} {R : Capacities O T}
    (D : Distribution S Scales.rows) (h : Large S s L.mass R.mass)
    (input : Local.Labels flow T L.loc L.total)
    (output : Local.Labels (rev flow) T R.loc R.total) (inst : Local.Instance flow T Y G.length) :
    ∃ M : Model (L.labels (h.parameters D).input) (R.labels (h.parameters D).output) G,
      ∃ C : Finset (Local.Candidate flow T),
      C.card ≤ Local.budget (Fintype.card V) T.card ∧ ∃ H ∈ C, Plan D Y M H :=
  first_gate_from_capacities D h input output inst (all_excluded s h.selected.mem)

end ATSP.Certificate.Tour.Table.Replay
