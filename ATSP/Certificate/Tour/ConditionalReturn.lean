/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.LowParts

/-!
# The conditional private return of code a

The choice of the maximizing upper half is made at the realized tail
of each lower output. Its value matches the term Vs of the actual
certificate. Every marginal is stated on original labels.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Table.Model

open ATSP.Scale.Ports

variable {I O V : Type*} [Fintype I] [Fintype O] {s : Scales.Row}
    {L : Labels I V s} {R : Labels O V s} {G : Geometry V} (M : Model L R G)

def conditional (k : O) (l : I) := 2 * (M.back (R.loc k)).half l

theorem conditional_law (k : O) : Probability (M.conditional k) :=
  (M.back (R.loc k)).top.toSelection.double.1

theorem conditional_cap (k : O) (l : I) : M.conditional k l ≤ 2*L.up l :=
  (M.back (R.loc k)).top.toSelection.double.2 l

theorem private_labels {τ : ℚ} (hd : L.mass ≤ τ) (ht : τ ≤ 1/2) :
    let Z := mixture R.lower M.conditional
    let P := coupling L.mass R.lower M.conditional
    Selection L.up τ (fun l => τ*Z l) ∧
    Selection L.up (τ-L.mass) (fun l => (τ-L.mass)*Z l) ∧
    (∀ k, ∑ l, P k l = L.mass*R.lower k) ∧
    (∀ l, ∑ k, P k l = L.mass*Z l) ∧
    (∀ l, (τ-L.mass)*Z l + ∑ k, P k l = τ*Z l) :=
  reroute R.lower_law M.conditional_law M.conditional_cap L.mass_pos.le hd ht

variable (x₀ y₀ : V)

theorem conditional_value (k : O) :
    avg (M.conditional k) (fun l => 1-G.length (R.loc k) (L.loc l)) =
    (M.value x₀ y₀ (R.loc k)).b + (M.value x₀ y₀ (R.loc k)).S := by
  let v := R.loc k
  have he (l : I) : 1-G.length (R.loc k) (L.loc l) =
      1-G.outMax v + L.arm (G.t v) l := (sub_add_sub_cancel _ _ _).symm
  simp only [he,avg_add,avg_const (M.conditional_law k)]
  exact congrArg (fun c : ℚ => 1-G.outMax v + c) (L.high_eq (G.t v) (M.back v).half)

theorem tail_average :
    avg R.lower (fun k => (M.value x₀ y₀ (R.loc k)).b + (M.value x₀ y₀ (R.loc k)).S) =
      Vs.eval ((M.names x₀ y₀).point 0 0) := by
  let N := M.names x₀ y₀
  let f := fun v => (M.value x₀ y₀ v).b + (M.value x₀ y₀ v).S
  have hs : avg N.μ (fun a => (N.realized t a).b + (N.realized t a).S) =
      avg R.lower (fun k => f (R.loc k)) := M.port_average x₀ y₀ f .t
  rw [avg_add] at hs
  change _ = (profile (N.point 0 0) t).b + (profile (N.point 0 0) t).S
  rw [N.point_profile]
  exact hs.symm

theorem private_saving :
    ∑ k, ∑ l, coupling L.mass R.lower M.conditional k l * (1-G.length (R.loc k) (L.loc l)) =
      L.mass * inside ((M.names x₀ y₀).point 0 0) .a := by
  rw [coupled_cost L.mass R.lower M.conditional (fun k l => 1-G.length (R.loc k) (L.loc l))]
  change L.mass * avg R.lower (fun k =>
    avg (M.conditional k) (fun l => 1-G.length (R.loc k) (L.loc l))) = _
  simp only [M.conditional_value x₀ y₀,M.tail_average,inside]

end ATSP.Certificate.Tour.Table.Model
