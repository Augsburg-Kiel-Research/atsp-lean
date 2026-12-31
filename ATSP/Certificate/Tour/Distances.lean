/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Sampling

/-!
# Conditional distances for the four port distributions

The distance savings used in the pointwise argument are derived from
the finite label data. For farthest neighbours the two names use one
sample. No product formula is used for these choices.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Table.Model

variable {I O V : Type*} [Fintype I] [Fintype O] {s : Scales.Row}
    {L : Labels I V s} {R : Labels O V s} {G : Geometry V}
    (M : Model L R G) (x₀ y₀ : V)

theorem conditional_in (p : Port) (v : V) :
    avg (M.law x₀ y₀) (fun w => 1-G.length (draw L R G x₀ y₀ p.atVertex w) v) =
      (M.value x₀ y₀ v).into p := by
  have he (i : V) : 1-G.length i v = 1-G.inMax v + G.r v i :=
    (sub_add_sub_cancel _ _ _).symm
  simp only [he,avg_add,avg_const (M.probability x₀ y₀),M.port_average]
  cases p <;> rfl

theorem conditional_out (p : Port) (v : V) :
    avg (M.law x₀ y₀) (fun w => 1-G.length v (draw L R G x₀ y₀ p.atVertex w)) =
      (M.value x₀ y₀ v).outOf p := by
  have he (i : V) : 1-G.length v i = 1-G.outMax v + G.t v i :=
    (sub_add_sub_cancel _ _ _).symm
  simp only [he,avg_add,avg_const (M.probability x₀ y₀),M.port_average]
  cases p <;> rfl

theorem distances : (M.names x₀ y₀).Distances :=
  ⟨fun i j => (G.range i j).1,M.conditional_in x₀ y₀,M.conditional_out x₀ y₀,
    fun _ _ => rfl,fun _ _ => rfl⟩

end ATSP.Certificate.Tour.Table.Model
