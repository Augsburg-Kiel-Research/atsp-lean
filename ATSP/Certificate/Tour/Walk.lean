/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Envelope
public import ATSP.Local.Criterion

/-!
# Choosing the middle walk

This combines the local path lists with the certificate for the selected
scale. The envelope can be the finite one supplied here or any function
dominating the corresponding entries of (10). A larger envelope still
requires its own gate construction before using Lemma 4.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Table

open ATSP.Rank

variable {V I O : Type*} [DecidableEq V] [Fintype V] [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] {T : Finset V} {flow : Amount V}
    {A : Finset (Finset V)} {Y : A → ℚ} {U : T → T → ℚ}
    {s : Scales.Row} {L : Labels I T s} {R : Labels O T s} {G : Geometry T}
    {M : Model L R G} {p : ℚ}

omit [Fintype V] [DecidableEq I] [DecidableEq O] in
theorem Model.Dominates.reject (hu : M.Dominates p U) (hex : Excluded s)
    (hs : s ∈ Scales.rows) (hp : offset < p) (hl : p ≤ rate s.l)
    (i j : T) (ξ : ℚ) (hw : Local.Worst flow T Y G.length U p ξ i j)
    (hpiv : ∀ v rev, PivotValid ((M.value i j v).arms s ξ rev)) : False := by
  have he : (M.names i j).Pointwise s ξ p := by
    refine ⟨fun _ => rfl,fun _ => rfl,?_,?_⟩
    · intro r k
      rw [scoreAt_independent]
      exact (hu i j i j r k).trans_eq hw.main
    · intro a b r k
      rw [scoreAt_independent]
      exact (hu a b i j r k).trans (hw.other a b)
  have hb := bounds_of_mem hs
  have h : (M.names i j).Failure s ξ p :=
    ⟨hp,hl,hw.range,M.value_box i j,fun v => M.value_laws i j v hb,
      (M.fix_y i j).le,(M.fix_x i j).le,M.threshold_x i j,M.threshold_y i j,
      M.distances i j,he,hpiv⟩
  exact Names.no_failure hex hs h

/-- Lemma 5 for any envelope dominating all entries at the maximizing
halves of every possible endpoint pair. -/
theorem middle_walk (input : Local.Labels flow T L.loc L.total)
    (output : Local.Labels (rev flow) T R.loc R.total) (h : Local.Instance flow T Y G.length)
    (hu : M.Dominates p U) (hex : Excluded s) (hs : s ∈ Scales.rows)
    (hp : offset < p) (hl : p ≤ rate s.l) :
    ∃ C : Finset (Local.Candidate flow T), C.card ≤ Local.budget (Fintype.card V) T.card ∧
      ∃ H ∈ C, H.Good Y U p :=
  Local.choose_walk input output M h
    (hu.nonneg (bounds_of_mem hs) (offset_pos.trans hp).le) p (hu.reject hex hs hp hl)

/-- The finite maximum is attained by choices of halves and codes available
to the gate construction, with no maximizing choices assumed as inputs. -/
theorem middle_walk_exists (input : Local.Labels flow T L.loc L.total)
    (output : Local.Labels (rev flow) T R.loc R.total) (h : Local.Instance flow T Y G.length)
    (hex : Excluded s) (hs : s ∈ Scales.rows) (hp : offset < p) (hl : p ≤ rate s.l) :
    ∃ M : Model L R G, ∃ C : Finset (Local.Candidate flow T),
      C.card ≤ Local.budget (Fintype.card V) T.card ∧
      ∃ H ∈ C, H.Good Y (M.envelope p) p := by
  obtain ⟨m⟩ := Model.exists_of_bounds (bounds_of_mem hs) L R G
  exact ⟨m,middle_walk input output h (m.envelope_dominates p) hex hs hp hl⟩

end ATSP.Certificate.Tour.Table
