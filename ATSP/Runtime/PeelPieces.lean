/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Decompose
public import ATSP.Runtime.BoxSize
public import ATSP.Runtime.BoundScale

/-! # The bottleneck is a current entry, even for an arbitrary rational input

The heads of the arcs are distinct after pruning. Consequently the
bottleneck calculation never introduces a new denominator. This also
bounds the time on malformed residual data, without any supply promise.
-/

set_option maxHeartbeats 650000
@[expose] public section
namespace ATSP.Runtime.Decompose
open ATSP.Local Network Paths Finset

variable {V : Type} [DecidableEq V]

theorem pruned (s : V) (l : List V) : (s :: prune s l).Nodup := by
  induction l generalizing s with
  | nil => simp [prune]
  | cons i l ih =>
    have h := ih i
    rw [prune]
    dsimp only
    cases he : suffixAfter s (i :: prune i l) with
    | none => exact List.nodup_cons.mpr ⟨suffixAfter_none he,h⟩
    | some m =>
      obtain ⟨a,ha⟩ := suffixAfter_some he
      rw [ha] at h
      exact h.of_append_right

omit [DecidableEq V] in
theorem heads (s : V) (l : List V) (e : V × V)
    (h : e ∈ (s :: l).zip l) : e.2 ∈ l := by
  induction l generalizing s with
  | nil => simp at h
  | cons i l ih =>
    rcases List.mem_cons.mp h with rfl|hu
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ hu)

theorem visits_single (s : V) (l : List V) (h : l.Nodup) (e : V × V) :
    visits s l e = if e ∈ (s :: l).zip l then 1 else 0 := by
  induction l generalizing s with
  | nil => simp [visits]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    rw [visits,Pi.add_apply,ih _ hl]
    by_cases he : e = (s,i)
    · subst e
      have hn : (s,i) ∉ (i :: l).zip l := fun hu => hi (heads _ _ _ hu)
      simp [hn]
    · simp [he]

def links (p : Piece V) := (p.outside :: p.start :: p.tail).zip (p.start :: p.tail)

theorem single {p : Piece V} (hp : (p.start :: p.tail).Nodup) (e : V × V) :
    p.arcs e = if e ∈ links p then 1 else 0 := visits_single _ _ hp e

variable [Fintype V] {L : List V} {T : Finset V} {v : V}
    {f : Amount V} {p : Piece V}

theorem simple (h : pick L f T v = some p) : (p.start :: p.tail).Nodup := by
  unfold pick at h
  obtain ⟨q,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact pruned _ _

theorem limits_eq (hp : (p.start :: p.tail).Nodup) (f : Amount V) (m : ℚ) :
    limits f p m = insert m ((links p).toFinset.image f) := by
  have he : positive p.arcs = (links p).toFinset := by
    ext e
    by_cases h : e ∈ links p <;> simp [positive,single hp,h]
  rw [limits,he]
  refine congrArg (insert m) (image_congr ?_)
  intro e h
  simp [single hp,List.mem_toFinset.mp h]

theorem min_entry (hp : (p.start :: p.tail).Nodup) (f : Amount V) (m : ℚ) :
    bottleneck f p m = m ∨ ∃ e, bottleneck f p m = f e := by
  have h : bottleneck f p m ∈ limits f p m := min'_mem _ _
  rw [limits_eq hp,mem_insert] at h
  refine h.imp_right ?_
  intro hu
  obtain ⟨e,_,he⟩ := mem_image.mp hu
  exact ⟨e,he.symm⟩

end ATSP.Runtime.Decompose
