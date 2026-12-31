/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Decision

/-! # Packaging the successful search as a local decision

The proof in a trial is erased on execution. The ordered vertex list
restricts to the block without an ordering on the vertices themselves.
Repeated candidate walks are permitted and still count as trials.
-/

set_option synthInstance.maxSize 4096
@[expose] public section
namespace ATSP.Runtime.Decision
open Finset ATSP.Local Prices ATSP.Certificate.Tour

variable {V : Type*} [DecidableEq V] {B S T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {A : Finset (Finset V)} {L : ℚ} {s : Scales.Row}

def vertices (T : Finset V) (vs : List V) : List T :=
  vs.filterMap fun v => if h : v ∈ T then some ⟨v,h⟩ else none

theorem vertices_full {vs : List V} (hv : ∀ i, i ∈ vs) (i : T) : i ∈ vertices T vs :=
  List.mem_filterMap.mpr ⟨i.val,hv _,dite_eq_left i.property⟩

theorem vertices_nodup {vs : List V} (T : Finset V) (hn : vs.Nodup) :
    (vertices T vs).Nodup := by
  have he : (vertices T vs).map Subtype.val = vs.filter (fun v => decide (v ∈ T)) := by
    clear hn
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      unfold vertices at *
      by_cases h : v ∈ T <;> simp [h,ih]
  exact List.Nodup.of_map Subtype.val (he.symm ▸ hn.filter _)

def candidateEq : DecidableEq (Candidate x T) := fun a b =>
  decidable_of_iff (a.start = b.start ∧ a.stop = b.stop ∧ a.trail = b.trail)
    (by cases a; cases b; simp)

variable [Fintype V] {C : List (Candidate x T)} {vs : List T}
    (d : Data x φ Y S T L s) (ha : Reach.Active A Y)
    (hl : 0 < L) (hp : 0 < incoming φ T) (cmp : incoming φ T ≤ outgoing φ T)
    (he : outgoing φ T < 1/2) (hr : Scale.rowFor (1/outgoing φ T) 2 Scales.rows = some s)
    (hg : 117/200 + 1/100000000 < load s (incoming φ T) (outgoing φ T))
    (hc : C.length ≤ budget (Fintype.card V) T.card)

include ha hl hp cmp he hr hg hc

def pack (a : Trial x T) (found : search d.toGenericData A C vs = some a) :
    Local.Decision x φ Y S T :=
  letI : DecidableEq (Candidate x T) := candidateEq
  let ok := sound d.toGenericData ha found
  ⟨⟨L,hl,hp,cmp,he,s,d.toGenericData,C.toFinset,(List.toFinset_card_le C).trans hc,
    a.H,List.mem_toFinset.mpr ok.1,a.x₀,a.y₀,a.r,a.k⟩,hr,hg,ok.2.2.2⟩

/-- Convert the result directly to a decision consumable by the
existing deletion and scaled-plan proofs. -/
def build (order : List T) : Option (Local.Decision x φ Y S T) :=
  match found : search d.toGenericData A C order with
  | none => none
  | some a => some (pack d ha hl hp cmp he hr hg hc a found)

theorem build_spec (hv : ∀ i, i ∈ vs)
    (ok : ∃ H ∈ C, ∃ i j r k, d.succeeds H i j r k) :
    ∃ w, build d ha hl hp cmp he hr hg hc vs = some w ∧
      w.H ∈ C ∧ search d.toGenericData A C vs = some ⟨w.H,w.x₀,w.y₀,w.r,w.k⟩ := by
  obtain ⟨a,hs,hmem,_⟩ := complete _ ha hv ok
  refine ⟨pack d ha hl hp cmp he hr hg hc a hs,?_,hmem,hs⟩
  unfold build
  split
  · next eq => rw [hs] at eq; contradiction
  · next b eq =>
    have : a = b := Option.some.inj (hs.symm.trans eq)
    subst b
    rfl

omit ha hl hp cmp he hr hg hc in
theorem compact (p : Prices.Compact.Point V)
    (m : GenericData x φ (Prices.Compact.prices p B) S T L s)
    (order : List V) (hv : ∀ i, i ∈ order) (hn : order.Nodup)
    (hc : C.length ≤ budget (Fintype.card V) T.card)
    (ok : ∃ H ∈ C, ∃ i j r k, m.succeeds H i j r k) :
    (relevant (Reach.active p B) S T).card ≤ Fintype.card V ^ 2 ∧
    (trials C (vertices T order)).length ≤ limit (Fintype.card V) T.card ∧
    ∃ a, search m (Reach.active p B) C (vertices T order) = some a ∧
      a.H ∈ C ∧ m.succeeds a.H a.x₀ a.y₀ a.r a.k :=
  ⟨(relevant_count _ _ _).trans (Reach.active_spec p B).1,
    trials_bound hc (vertices_nodup _ hn),
    complete _ (Reach.active_spec p B).2 (vertices_full hv) ok⟩

end ATSP.Runtime.Decision
