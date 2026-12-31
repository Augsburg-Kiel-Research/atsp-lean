/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Walk
public import ATSP.Certificate.Tour.GateEstimate
import Mathlib.Tactic.Linarith

/-!
# Large-load branch at a first potentially low node

Raw labels need only carry nonnegative capacity totaling at least one.
The scale distribution supplies the remaining bounds used to choose the
middle walk. The conclusion includes (11) and the charge estimate for any
realization of the chosen code with the pointwise gate comparison.
-/

@[expose] public section
noncomputable section
namespace ATSP.Certificate.Tour.Table

open ATSP.Rank ATSP.Scale

variable {V I O : Type*} [DecidableEq V] [Fintype V] [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] {T : Finset V} {flow : Amount V}
    {A : Finset (Finset V)} {Y : A → ℚ} {S : Finset ℝ} {s : Scales.Row}

/-- Label data prior to selecting the scale row. -/
structure Capacities (I V : Type*) [Fintype I] where
  loc : I → V
  up : I → ℚ
  lo : I → ℚ
  up_nn : ∀ i, 0 ≤ up i
  lo_nn : ∀ i, 0 ≤ lo i
  unit : 1 ≤ ∑ i, (up i + lo i)

namespace Capacities

variable (L : Capacities I V)

def total (i : I) := L.up i + L.lo i
def mass := ∑ i, L.lo i

def labels (h : 27/100 ≤ L.mass ∧ L.mass ≤ rate s.e) : Labels I V s :=
  ⟨L.loc,L.up,L.lo,L.up_nn,L.lo_nn,L.unit,h.1,h.2⟩

end Capacities

variable {G : Geometry T} {L : Labels I T s} {R : Labels O T s} {M : Model L R G}

omit [Fintype V] [DecidableEq I] [DecidableEq O] in
/-- A successful trial pays for the fractional gate estimate even after a
half tolerance has been set aside. -/
theorem gate_paid (D : Distribution S Scales.rows) (h : Large S s L.mass R.mass)
    (H : Local.Candidate flow T) (x₀ y₀ : T) (r : ArmChoice) (k : Code)
    (hg : 2 + momentQ s L.mass R.mass + 1/100000000 -
      M.entry (momentQ s L.mass R.mass) H.start H.stop x₀ y₀ r k ≤ H.value Y)
    {f : Charge}
    (hc : M.GateEstimate L.mass R.mass (Local.fare Y H.start H.trail)
      H.start H.stop x₀ y₀ r k f) :
    expectation D.law f ≤ allowance * (Local.weighted Y (Local.see H.start H.trail):ℝ) -
      eps/2 := by
  have he := hc.mean D h
  have hb := (Rat.cast_le (K := ℝ)).mpr hg
  simp only [Local.Candidate.value,Local.score,B,Rat.cast_add,Rat.cast_sub,
    Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_mul] at hb
  unfold allowance eps
  unfold eps at he
  linarith only [he,hb]

/-- Simultaneous choice of a candidate and the entry used in its charge. -/
def Plan (D : Distribution S Scales.rows) (Y : A → ℚ) (M : Model L R G)
    (H : Local.Candidate flow T) : Prop :=
  H.Good Y (M.envelope (momentQ s L.mass R.mass)) (momentQ s L.mass R.mass) ∧
  ∃ x₀ y₀ r k, ∀ f,
    M.GateEstimate L.mass R.mass (Local.fare Y H.start H.trail)
      H.start H.stop x₀ y₀ r k f →
    expectation D.law f ≤ allowance * (Local.weighted Y (Local.see H.start H.trail):ℝ) -
      eps/2

theorem first_gate_plan (D : Distribution S Scales.rows) (h : Large S s L.mass R.mass)
    (input : Local.Labels flow T L.loc L.total)
    (output : Local.Labels (rev flow) T R.loc R.total) (inst : Local.Instance flow T Y G.length)
    (hex : Excluded s) :
    ∃ M : Model L R G, ∃ C : Finset (Local.Candidate flow T),
      C.card ≤ Local.budget (Fintype.card V) T.card ∧ ∃ H ∈ C, Plan D Y M H := by
  obtain ⟨hp,hl⟩ := (h.parameters D).interval
  obtain ⟨m,C,hC,H,hH,hg⟩ := middle_walk_exists input output inst hex h.selected.mem hp hl
  obtain ⟨x₀,y₀,r,k,he⟩ := m.envelope_attained (momentQ s L.mass R.mass) H.start H.stop
  refine ⟨m,C,hC,H,hH,hg,x₀,y₀,r,k,?_⟩
  unfold Local.Candidate.Good at hg
  rw [he] at hg
  exact fun _ => gate_paid D h H x₀ y₀ r k hg

theorem first_gate_from_capacities {L : Capacities I T} {R : Capacities O T}
    (D : Distribution S Scales.rows) (h : Large S s L.mass R.mass)
    (input : Local.Labels flow T L.loc L.total)
    (output : Local.Labels (rev flow) T R.loc R.total) (inst : Local.Instance flow T Y G.length)
    (hex : Excluded s) :
    ∃ M : Model (L.labels (h.parameters D).input) (R.labels (h.parameters D).output) G,
      ∃ C : Finset (Local.Candidate flow T),
      C.card ≤ Local.budget (Fintype.card V) T.card ∧ ∃ H ∈ C, Plan D Y M H :=
  first_gate_plan (L := L.labels (h.parameters D).input) (R := R.labels (h.parameters D).output)
    D h input output inst hex

end ATSP.Certificate.Tour.Table
