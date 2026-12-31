/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeTicketKeys
public import ATSP.Runtime.DPSubset

/-! # The return solver's joint numbering agrees with the subdivided numbering -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Prices.Compact

namespace Wiring
variable {U E : Type} [DecidableEq U] [DecidableEq E] {vs : List U} {es : List E}

omit [DecidableEq U] [DecidableEq E] in
theorem mapped_index {I A : Type} [DecidableEq I] [DecidableEq A] (l : List I) (i : I)
    (a : I → A) (ha : Function.Injective a) : (l.map a).idxOf (a i) = l.idxOf i := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons,List.idxOf_cons,List.idxOf_cons,ih]
    simp [ha.eq_iff]

theorem dedup (vs : List U) (es : List E) :
    (Return.either vs es).dedup = Return.either vs.dedup es.dedup := by
  have hd : List.Disjoint (vs.map (Sum.inl : U → U ⊕ E)) (es.map Sum.inr) := by
    intro i hi he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    simp at he
  rw [Return.either,hd.dedup_append,List.dedup_map_of_injective Sum.inl_injective,
    List.dedup_map_of_injective Sum.inr_injective]
  rfl

private theorem num_index {I : Type} [DecidableEq I] {l : List I} (h : ∀ i, i ∈ l) (i : I) :
    (Return.numbered h i).val = l.dedup.idxOf i := rfl

attribute [local instance 5000] instBEqOfDecidableEq

theorem numbering (hv : ∀ i, i ∈ vs) (he : ∀ i, i ∈ es) (i : U ⊕ E) :
    (Return.numbered (Return.either_full hv he) i).val =
      (Flow.numbering (Return.numbered hv) (Return.numbered he) i).val := by
  rw [num_index]
  rw [dedup,Return.either]
  cases i with
  | inl v =>
    rw [List.idxOf_append_of_mem (by simp [hv])]
    exact mapped_index vs.dedup v Sum.inl Sum.inl_injective
  | inr j =>
    rw [List.idxOf_append_of_notMem (by simp),List.length_map,
      mapped_index _ _ Sum.inr Sum.inr_injective]
    rfl

variable [Fintype U] [Fintype E]

omit [DecidableEq E] [Fintype U] in
private theorem solve_ext (C : Network.Circuit U E) {m n : ℕ} (a : U ⊕ E ≃ Fin m)
    (b : U ⊕ E ≃ Fin n) (h : ∀ i, (a i).val = (b i).val) :
    Flow.solve C a = Flow.solve C b := by
  have eq := Fintype.card_congr (a.symm.trans b)
  rw [Fintype.card_fin,Fintype.card_fin] at eq
  subst n
  exact congrArg (Flow.solve C) (Equiv.ext (fun i => Fin.ext (h i)))

omit [Fintype U] in
theorem solve (C : Network.Circuit U E) (hv : ∀ i, i ∈ vs) (he : ∀ i, i ∈ es) :
    Flow.solve C (Flow.numbering (Return.numbered hv) (Return.numbered he)) =
      Flow.solve C (Return.numbered (Return.either_full hv he)) :=
  solve_ext C _ _ (fun i => (numbering hv he i).symm)

end Wiring

end ATSP.Runtime.ReturnTime
