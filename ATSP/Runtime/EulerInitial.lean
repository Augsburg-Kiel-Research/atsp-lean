/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerSparse
public import ATSP.Runtime.PriceMachine

/-! # Shortest support walk computed from the metric input alone -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.EulerPaths
open ATSP.Machine Pricing Turing.MultiTapeTM

def connector (z : Case) :=
  (Paths.shortest (List.finRange z.n) z.a.1 Finset.univ
    (Sparse.edge z.a.2 {z.s,z.t}) z.s z.t).map (List.map Fin.val)

theorem entry_time : Runs Case.data connector := by
  have v := Runs.input Case.data
  exact numbered_time (n := Case.n) (order := fun z => List.finRange z.n)
    (x := fun z => z.a.1) (D := fun _ => Finset.univ)
    (p := fun z => z.a.2) (B := fun z => {z.s,z.t}) (s := Case.s) (t := Case.t)
    v.fst.fst (fin_order v.fst.fst) book_time.fst.fst (vertices v.fst.fst)
    book_time.snd v.fst.snd.fst v.fst.snd.snd

theorem binary_connector : MetricTape.Binary (fun z : Case => MetricTape.input z.c z.s z.t)
    (fun z => code (connector z)) :=
  MetricTape.binary_of_runs (z := Case.input) (g := connector) Flat.flat_time entry_time
    (ComputableInPolyTime.id' (encIn := code))

end ATSP.Runtime.EulerPaths
