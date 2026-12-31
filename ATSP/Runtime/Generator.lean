/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Open
public import ATSP.Local.Criterion

/-! # Interface between the pivot construction and the decision procedure -/

@[expose] public section
namespace ATSP.Runtime.Pivot
open Finset ATSP.Path Scale.Ports Certificate.Tour Rank Local
variable {V : Type} [DecidableEq V] [Fintype V]

abbrev Generator (V : Type) [DecidableEq V] :=
  List V → List (Finset V) → Amount V → (T : Finset V) → List T →
  (A : Finset (Finset V)) → (A → ℚ) → (T → T → ℚ) → List (Process.Walk V)

def Adequate (gen : Generator V) : Prop :=
  ∀ {L : List V} {As : List (Finset V)} {x : Amount V} {T : Finset V} {vs : List T}
    {A : Finset (Finset V)} {Y : A → ℚ} {s : Scales.Row}
    {R W : Table.Labels (V × V) T s} {G : Table.Geometry T}
    (_ : ∀ i, i ∈ L) (_ : As.toFinset = A) (_ : ∀ i, i ∈ vs) (_ : vs.length ≤ T.card)
    (_ : Instance x T Y G.length)
    (_ : Labels x T R.loc R.total) (_ : Labels (rev x) T W.loc W.total)
    (M : Table.Model R W G) {U : T → T → ℚ} (_ : ∀ i j, 0 ≤ U i j) (p : ℚ)
    (_ : ∀ i j ξ, Worst x T Y G.length U p ξ i j →
      (∀ v r, Table.PivotValid ((M.value i j v).arms s ξ r)) → False),
    let C := gen L As x T vs A Y G.length
    C.length ≤ budget (Fintype.card V) T.card ∧
    ∃ H : Candidate x T, (H.start.val,H.stop.val,H.trail) ∈ C ∧ H.Good Y U p

end ATSP.Runtime.Pivot
