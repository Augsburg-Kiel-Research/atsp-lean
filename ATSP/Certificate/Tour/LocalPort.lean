/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Model
public import ATSP.Local.Labels

/-! # The two port interfaces for the local path lists -/

@[expose] public section
namespace ATSP.Certificate.Tour.Table

open ATSP.Scale.Ports

variable {I O V : Type*} [Fintype I] [Fintype O] {s : Scales.Row}
    {L : Labels I V s} {R : Labels O V s} {G : Geometry V}

namespace Labels.Optimum

theorem marginals {f : V → ℚ} (A : L.Optimum f) (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    ATSP.Local.Marginals L.total (L.arm f) A.F (A.P/2 + rate s.e*A.H) :=
  ATSP.Local.marginals A.top (fun _ => h _) L.lo_nn A.best
    (L.law f) (L.low_range h).1 L.small

end Labels.Optimum

namespace Model

variable (M : Model L R G) (x₀ y₀ v : V)

theorem input_bound (i : V) : G.length i v ≤ 1 - (M.value x₀ y₀ v).a := by
  change _ ≤ 1-(1-G.inMax v)
  rw [sub_sub_cancel]
  exact G.incoming _ _

theorem output_bound (i : V) : G.length v i ≤ 1 - (M.value x₀ y₀ v).b := by
  change _ ≤ 1-(1-G.outMax v)
  rw [sub_sub_cancel]
  exact G.outgoing _ _

theorem input_far : ∃ i, G.length i v = 1 - (M.value x₀ y₀ v).a :=
  ⟨G.pred v,(sub_sub_cancel 1 (G.inMax v)).symm⟩

theorem output_far : ∃ i, G.length v i = 1 - (M.value x₀ y₀ v).b :=
  ⟨G.succ v,(sub_sub_cancel 1 (G.outMax v)).symm⟩

theorem input_marginals :
    ATSP.Local.Marginals L.total (fun i => 1-(M.value x₀ y₀ v).a-G.length (L.loc i) v)
      (M.value x₀ y₀ v).F ((M.value x₀ y₀ v).P/2 + rate s.e*(M.value x₀ y₀ v).H) := by
  rw [show 1-(M.value x₀ y₀ v).a = G.inMax v from sub_sub_cancel 1 _]
  exact (M.input v).marginals (G.r_range v)

theorem output_marginals :
    ATSP.Local.Marginals R.total (fun i => 1-(M.value x₀ y₀ v).b-G.length v (R.loc i))
      (M.value x₀ y₀ v).J ((M.value x₀ y₀ v).Q/2 + rate s.e*(M.value x₀ y₀ v).G) := by
  rw [show 1-(M.value x₀ y₀ v).b = G.outMax v from sub_sub_cancel 1 _]
  exact (M.output v).marginals (G.t_range v)

end Model
end ATSP.Certificate.Tour.Table
