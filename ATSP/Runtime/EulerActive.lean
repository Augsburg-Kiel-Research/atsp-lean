/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerProgram

/-!
# Ignoring the physical endpoint of an unused wire

Arc labels of the two kinds are kept separate until their records
are assembled. Unused rows contribute no arc copies regardless of the
starting vertex of the corresponding physical walk.
-/

@[expose] public section
namespace ATSP.Runtime.EulerStack
variable {V A E K : Type} [DecidableEq A]

theorem replace_source (name : V ↪ A) (order : List V) (s t u : V) (l : List V)
    (ids : List E) (z : E → ℚ) (src dst : E → V) (w : E → List V)
    (h : ∀ i, z i ≠ 0 → src i = dst i) :
    execute (encode name order s t u l ids z src w) =
    execute (encode name order s t u l ids z dst w) := by
  simp only [execute,encode,program,pool,rows,List.map_map,List.flatMap_map]
  have he (cap : ℕ) (i : E) :
      emit cap (label name (z i,src i,w i)) = emit cap (label name (z i,dst i,w i)) := by
    by_cases hz : z i = 0
    · simp [emit,label,hz,show copies cap 0 = 0 from by
        simpa using copies_eq (Nat.zero_le cap)]
    rw [h i hz]
  simp only [Function.comp_def,he]

def ids (es : List E) (ks : List K) := es.map (Sum.inl (β := K)) ++ ks.map Sum.inr

theorem ids_nodup {es : List E} {ks : List K} (he : es.Nodup) (hk : ks.Nodup) :
    (ids es ks).Nodup := by
  rw [ids,List.nodup_append]
  exact ⟨he.map Sum.inl_injective,hk.map Sum.inr_injective,by
    intro i hi j hj h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
    cases h⟩

theorem ids_full {es : List E} {ks : List K} (he : ∀ i, i ∈ es) (hk : ∀ i, i ∈ ks) :
    ∀ i, i ∈ ids es ks := by
  rintro (e|k) <;> simp [ids,he,hk]

end ATSP.Runtime.EulerStack
