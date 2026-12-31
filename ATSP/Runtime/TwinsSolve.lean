/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Match
public import ATSP.Runtime.TwinsEncode
public import ATSP.Runtime.TwinsDecode

/-! # Computing two internally disjoint paths by minimum-cost assignment -/

@[expose] public section
namespace ATSP.Runtime.Twins

variable {U : Type} [Fintype U] [DecidableEq U]

instance (R : U → U → Prop) [DecidableRel R] (s t : U) : DecidableRel (Allowed R s t) := by
  intro i j
  unfold Allowed
  infer_instance

@[instance_reducible] def augmented (o : BoxLP.Order U) : BoxLP.Order (Node U) := (BoxLP.finOrder 2).sum o

omit [DecidableEq U] in
theorem dimension (o : BoxLP.Order U) : (augmented o).items.length = 2 + Fintype.card U := by
  simp only [BoxLP.Order.length,Node,Fintype.card_sum,Fintype.card_fin]

def find (o : BoxLP.Order U) (R : U → U → Prop) [DecidableRel R] (s t : U) : Fin 2 → List U :=
  let v := augmented o
  let f := Match.solve v.items v.full (Match.penalty (Allowed R s t))
  decode f

theorem find_spec (o : BoxLP.Order U) {R : U → U → Prop} [DecidableRel R] {s t : U}
    (hst : s ≠ t) (hex : ∃ P, Pair R s t P) : Pair R s t (find o R s t) := by
  obtain ⟨P,hP⟩ := hex
  let v := augmented o
  obtain ⟨hf,hr⟩ := Match.permitted v.items v.full (Allowed R s t) hP.permutation
  exact decode_spec hst hf hr

end ATSP.Runtime.Twins
