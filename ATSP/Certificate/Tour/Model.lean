/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Labels
import Mathlib.Tactic.FinCases

/-!
# The seventeen savings at each true vertex

The chosen input half maximizes the incoming saving at the second endpoint.
The chosen output half maximizes the outgoing saving at the first endpoint.
The three optimizing selections at a vertex are independent of this choice.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Table

open ATSP.Scale.Ports

variable {I O V : Type*} [Fintype I] [Fintype O] {s : Scales.Row}

structure Model (L : Labels I V s) (R : Labels O V s) (G : Geometry V) where
  input : ∀ v, L.Optimum (G.r v)
  output : ∀ v, R.Optimum (G.t v)
  back : ∀ v, L.Optimum (G.t v)

namespace Model

theorem exists_of_bounds (hs : Bounds s) (L : Labels I V s) (R : Labels O V s) (G : Geometry V) :
    Nonempty (Model L R G) :=
  ⟨fun v => Classical.choice (L.optimum_exists hs _ (G.r_range v)),
   fun v => Classical.choice (R.optimum_exists hs _ (G.t_range v)),
   fun v => Classical.choice (L.optimum_exists hs _ (G.t_range v))⟩

variable {L : Labels I V s} {R : Labels O V s} {G : Geometry V}
    (M : Model L R G) (x₀ y₀ v : V)

def value : Profile :=
  ⟨fun n => match n.val with
    | 0 => 1-G.inMax v
    | 1 => 1-G.outMax v
    | 2 => (M.input v).F
    | 3 => (M.output v).F
    | 4 => (M.input v).P
    | 5 => (M.output v).P
    | 6 => (M.back v).P
    | 7 => L.lowGain (G.r v)
    | 8 => R.lowGain (G.r v)
    | 9 => R.lowGain (G.t v)
    | 10 => L.lowGain (G.t v)
    | 11 => L.highGain (G.r v) (M.input y₀).half
    | 12 => L.highGain (G.t v) (M.input y₀).half
    | 13 => R.highGain (G.r v) (M.output x₀).half
    | 14 => R.highGain (G.t v) (M.output x₀).half
    | 15 => (M.input v).H
    | _ => (M.output v).H⟩

theorem value_box : (M.value x₀ y₀ v).Box := by
  intro n
  fin_cases n
  · exact ⟨sub_nonneg.mpr (G.range _ _).2,sub_le_self _ (G.range _ _).1⟩
  · exact ⟨sub_nonneg.mpr (G.range _ _).2,sub_le_self _ (G.range _ _).1⟩
  · exact (M.input v).F_range (G.r_range v)
  · exact (M.output v).F_range (G.t_range v)
  · exact (M.input v).P_range (G.r_range v)
  · exact (M.output v).P_range (G.t_range v)
  · exact (M.back v).P_range (G.t_range v)
  · exact L.low_range (G.r_range v)
  · exact R.low_range (G.r_range v)
  · exact R.low_range (G.t_range v)
  · exact L.low_range (G.t_range v)
  · exact L.high_range (G.r_range v) (M.input y₀).top.toSelection
  · exact L.high_range (G.t_range v) (M.input y₀).top.toSelection
  · exact R.high_range (G.r_range v) (M.output x₀).top.toSelection
  · exact R.high_range (G.t_range v) (M.output x₀).top.toSelection
  · exact (M.input v).H_range (G.r_range v)
  · exact (M.output v).H_range (G.t_range v)

theorem value_laws (hs : Bounds s) : Profile.Laws s (M.value x₀ y₀ v) := by
  obtain ⟨hi,hF,hm⟩ := (M.input v).rows hs (G.r_range v)
  obtain ⟨ho,hJ,hn⟩ := (M.output v).rows hs (G.t_range v)
  exact ⟨(M.input v).dominates (M.input y₀).top.toSelection,
    (M.back v).dominates (M.input y₀).top.toSelection,
    (M.output v).dominates (M.output x₀).top.toSelection,
    hi,ho,hF,hJ,hm,hn⟩

theorem fix_y : (M.value x₀ y₀ y₀).P = (M.value x₀ y₀ y₀).c := rfl
theorem fix_x : (M.value x₀ y₀ x₀).Q = (M.value x₀ y₀ x₀).r := rfl

theorem threshold_x :
    ∃ r, AtThreshold (rate s.e) (M.value x₀ y₀ x₀).J (M.value x₀ y₀ x₀).Q
      (M.value x₀ y₀ x₀).g (M.value x₀ y₀ x₀).G r :=
  ⟨_,(M.output x₀).threshold (G.t_range x₀)⟩

theorem threshold_y :
    ∃ r, AtThreshold (rate s.e) (M.value x₀ y₀ y₀).F (M.value x₀ y₀ y₀).P
      (M.value x₀ y₀ y₀).f (M.value x₀ y₀ y₀).H r :=
  ⟨_,(M.input y₀).threshold (G.r_range y₀)⟩

/-- Only the maximizing selections at the pivot are used in (14)–(16). -/
def arms (ξ : ℚ) (rev : Bool) : Arms :=
  if rev then
    ⟨1-G.outMax v,1-G.inMax v,(M.output v).F,(M.input v).F,
      (M.output v).P / 2 + rate s.e * (M.output v).H,ξ⟩
  else
    ⟨1-G.inMax v,1-G.outMax v,(M.input v).F,(M.output v).F,
      (M.input v).P / 2 + rate s.e * (M.input v).H,ξ⟩

theorem value_arms (ξ : ℚ) (rev : Bool) :
    (M.value x₀ y₀ v).arms s ξ rev = M.arms v ξ rev := by cases rev <;> rfl

end Model
end ATSP.Certificate.Tour.Table
