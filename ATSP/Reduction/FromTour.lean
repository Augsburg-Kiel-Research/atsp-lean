/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.CostSize
public import ATSP.Scaled.Seeded
import Mathlib.Tactic.NormNum

/-!
# Applying the tour guarantee to the prescribed-path problem

The implementation takes a family of tour routines on subtypes. Separately,
existence of good tours on all these subtypes entails existence of a single
family valid for every path request and every positive rational tolerance.
-/

@[expose] public section
namespace ATSP.Reduction

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {m : ℕ} {s t : V} {ε : ℚ}
    {v : Fin m → V} {c : DirectedMetric V}

def tourFactor : ℚ := 5664071 / 1000000

theorem tourFactor_ge : 1 ≤ tourFactor := by norm_num [tourFactor]

theorem of_tour_guarantee {sub : Solver V}
    (ho : ∀ U : Finset V, ∀ r : U, Cover.Guarantee (onPart c U) r (sub U r) tourFactor)
    (hs : s ≠ t) (he : 0 < ε) (hv : Function.Surjective v) :
    Guarantee c s t (tourFactor+ε) (algorithm c sub tourFactor ε s t v) :=
  algorithm_of_lp hs tourFactor_ge he ho hv

omit [Fintype V] in
theorem solver_exists (c : DirectedMetric V)
    (sel : ∀ U : Finset V, Scaled.TourSelect U) :
    ∃ sub : Solver V, SubtourLP c tourFactor sub := by
  have hh (U : Finset V) (r : U) :=
    Scaled.general_tour (sel U) (onPart c U) r
  choose sub hs using hh
  exact ⟨sub,hs⟩

theorem transfer_selected (c : DirectedMetric V) (sel : ∀ U : Finset V, Scaled.TourSelect U) :
    ∃ sub : Solver V, ∀ (s t : V), s ≠ t → ∀ ε : ℚ, 0 < ε →
      ∀ {m : ℕ} (v : Fin m → V), Function.Surjective v →
        Guarantee c s t (tourFactor+ε) (algorithm c sub tourFactor ε s t v) ∧
          (execution c sub tourFactor ε s t v).2 ≤ runBound tourFactor ε (Fintype.card V) := by
  obtain ⟨sub,ho⟩ := solver_exists c sel
  exact ⟨sub,fun _ _ hs _ he _ _ hv =>
    ⟨algorithm_of_lp hs tourFactor_ge he ho hv,execution_bound tourFactor_ge he
      (ho.oracle tourFactor_ge) hv⟩⟩

theorem prescribed_path (c : DirectedMetric V) (sel : ∀ U : Finset V, Scaled.TourSelect U)
    (hs : s ≠ t) (he : 0 < ε) (hv : Function.Surjective v) :
    ∃ xs, Guarantee c s t (5.664071+ε) xs := by
  obtain ⟨sub,h⟩ := transfer_selected c sel
  rw [show (5.664071:ℚ) = tourFactor by norm_num [tourFactor]]
  exact ⟨_,(h s t hs ε he v hv).1⟩

theorem indexed_theorem_two {s t : Fin m} (c : DirectedMetric (Fin m))
    (sel : ∀ U : Finset (Fin m), Scaled.TourSelect U) (hs : s ≠ t) (he : 0 < ε) :
    ∃ sub : Solver (Fin m), SubtourLP c tourFactor sub ∧
      Guarantee c s t (5.664071+ε) (indexedPath c sub tourFactor ε s t) := by
  obtain ⟨sub,ho⟩ := solver_exists c sel
  rw [show (5.664071:ℚ) = tourFactor by norm_num [tourFactor]]
  exact ⟨sub,ho,indexed_spec hs tourFactor_ge he ho⟩

theorem finite_theorem_two (c : DirectedMetric V) (sel : ∀ U : Finset V, Scaled.TourSelect U)
    (hs : s ≠ t) (he : 0 < ε) : ∃ xs, Guarantee c s t (5.664071+ε) xs :=
  prescribed_path c sel hs he (Fintype.equivFin V).symm.surjective

end ATSP.Reduction
