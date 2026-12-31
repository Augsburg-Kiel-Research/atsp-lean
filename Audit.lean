/- SPDX-License-Identifier: Apache-2.0 -/
module

import all ATSP
import all Solution
-- verify.sh inserts the individual private imports here.
meta import Lean.Util.CollectAxioms

/-! Reject any custom axiom or proof hole in the project, even in a helper. -/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  let mut count : Nat := 0
  let mut proofs : Nat := 0
  for (decl, info) in env.constants do
    let some idx := env.getModuleIdxFor? decl | continue
    let origin := env.header.moduleNames[idx.toNat]!
    if (!(`ATSP).isPrefixOf origin && origin != `Solution) || info.isUnsafe then continue
    let extra := (← collectAxioms decl).filter fun a => !allowed.contains a
    unless extra.isEmpty do
      throwError "Unexpected axioms in {decl} from {origin}: {extra}"
    count := count + 1
    if info.isTheorem then proofs := proofs + 1
  if proofs == 0 then throwError "Empty ATSP audit"
  logInfo m!"Audited {count} ATSP and Solution declarations ({proofs} theorems)."

#print axioms ATSP.tourFeasible_iff_rootFlows
#print axioms ATSP.pathFeasible_iff_closePath
#print axioms ATSP.Network.round
#print axioms ATSP.shortcut_spec
#print axioms ATSP.Certificate.infeasible
#print axioms ATSP.Certificate.PathBound.combine
#print axioms ATSP.Prices.tour
#print axioms ATSP.Prices.path
#print axioms ATSP.Rank.exists_labelled_split
#print axioms ATSP.Network.euler_spec
#print axioms ATSP.exists_min_cycleCover
#print axioms ATSP.Cover.logarithmic
#print axioms ATSP.Cover.through_63_tour
