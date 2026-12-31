/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Open
public import ATSP.Runtime.BoxRunner

/-! # A bounded representation of the deletion history

A split for W is frozen at the first state where W opens. Store that
state as a set, which suffices to regenerate the same rational answer.
Each high test contributes one bit to the constraints on later zones.
The walk itself is regenerated only when writing the output records.
-/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 850000
@[expose] public section
namespace ATSP.Runtime.Process.Journal
open BoxLP Reach Rank Finset

structure Note (V : Type) where
  prior : Finset V
  zone : Finset V
  region : Finset V
  origin : Finset V
  clear : Bool
  high : Bool

abbrev State (V : Type) := Finset V × List (Note V)

variable {V : Type} [DecidableEq V] [Fintype V] [Order V]
    (x : Amount V) (A : Finset (Finset V)) (L : List V) (pick : Picker V)

def split (S W : Finset V) := SplitLP.atVisit (solver standard) x S W

def Note.record (m : Note V) : Record V :=
  let q := split x m.origin m.region
  ⟨m.prior,m.zone,m.region,q,pick m.prior m.zone q m.clear⟩

def first (p : State V) (W : Finset V) :=
  (((p.2.filter fun m => decide (W ∈ opened A m.prior)).map Note.prior).headD p.1)

def flow (p : State V) : Flow V := fun W => split x (first A p W) W

def allow (m : Note V) (W T : Finset V) :=
  if m.region = W ∧ T ⊆ m.zone then m.high else true

def flags (p : State V) : Flags V := fun W T => p.2.all (fun m => allow m W T)

def high (q : Amount V) (T : Finset V) :=
  decide (1/2 ≤ outgoing q T ∧ 1/2 ≤ outgoing (rev (x-q)) T)

def note (p : State V) (T W : Finset V) : Note V :=
  ⟨p.1,T,W,first A p W,flags p W T,high x (flow x A p W) T⟩

def update (p : State V) (T W : Finset V) : State V :=
  let m := note x A p T W
  let w := pick p.1 T (flow x A p W) (flags p W T)
  (p.1 ∪ (w.1 :: w.2.2).toFinset,p.2 ++ [m])

def step (p : State V) : State V :=
  if p.1 = univ then p else
  match locate L x A p.1 with
  | none => p
  | some (T,W) => update x A pick p T W

def iterate (p : State V) : ℕ → State V
  | 0 => p
  | k+1 => step x A L pick (iterate p k)

theorem iterate_step (p : State V) (k : ℕ) :
    iterate x A L pick p (k+1) = iterate x A L pick (step x A L pick p) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate,ih,← iterate]

theorem length (p : State V) (k : ℕ) :
    (iterate x A L pick p k).2.length ≤ p.2.length + k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [iterate,step]
    split
    · exact ih.trans (by omega)
    split
    · exact ih.trans (by omega)
    · simp only [update,List.length_append,List.length_cons,List.length_nil]
      omega

def Good (p : State V) : Prop := ∀ m ∈ p.2, m.prior ⊆ p.1

theorem good_update {p : State V} (hp : Good p) (T W : Finset V) :
    Good (update x A pick p T W) := by
  intro m hm
  rcases List.mem_append.mp hm with hm|hm
  · exact (hp m hm).trans subset_union_left
  · rw [List.mem_singleton.mp hm]
    exact subset_union_left

omit [Order V] in
theorem first_append {p : State V} (hp : Good p) (S : Finset V) (m : Note V) (h : m.prior = p.1)
    (D : Finset V) :
    first A (S,p.2 ++ [m]) D = if D ∈ opened A p.1 then first A p D else S := by
  by_cases hd : D ∈ opened A p.1
  · rw [ite_eq_left hd]
    simp only [first,List.filter_append,List.map_append,List.filter_cons,h,hd,decide_true,
      List.filter_nil,List.map_cons,List.map_nil,ite_true]
    cases (p.2.filter fun m => decide (D ∈ opened A m.prior)).map Note.prior <;> rfl
  · have he : (p.2.filter fun m => decide (D ∈ opened A m.prior)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      rw [decide_eq_true_eq]
      intro hm
      apply hd
      rcases mem_insert.mp hm with rfl|hu
      · exact mem_insert_self _ _
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
      exact mem_insert_of_mem (mem_filter.mpr ⟨h₁,fun h => h₂ (Disjoint.mono_right (hp a ha) h)⟩)
    rw [ite_eq_right hd]
    simp only [first,List.filter_append,he,List.filter_cons,h,hd,decide_false,
      List.filter_nil,List.map_nil,Bool.false_eq_true,ite_false,List.nil_append,List.headD_nil]

theorem flow_update {p : State V} (hp : Good p) (T W : Finset V) :
    flow x A (update x A pick p T W) =
      extend (solver standard) x A p.1 (update x A pick p T W).1 (flow x A p) := by
  funext D
  let U := (update x A pick p T W).1
  change split x (first A (U,p.2 ++ [note x A p T W]) D) D =
    if D ∈ opened A p.1 then split x (first A p D) D else split x U D
  rw [first_append A hp _ _ rfl]
  split <;> rfl

theorem flags_update (p : State V) (T W : Finset V) :
    flags (update x A pick p T W) = mark x (flow x A p W) W T (flags p) := by
  funext D U
  simp only [flags,update,List.all_append,List.all_cons,List.all_nil,Bool.and_true]
  rfl

theorem agrees {p : State V} (hp : Good p) (k : ℕ) :
    (iterate x A L pick p k).2.map (Note.record x pick) =
      p.2.map (Note.record x pick) ++
        execute (solver standard) L x A pick k p.1 (flow x A p) (flags p) := by
  induction k generalizing p with
  | zero => simp [iterate,execute]
  | succ k ih =>
    rw [iterate_step,execute]
    by_cases h : p.1 = univ
    · have stay : step x A L pick p = p := ite_eq_left h
      rw [stay,ite_eq_left h,ih hp]
      cases k <;> simp [execute,h]
    rw [ite_eq_right h,step,ite_eq_right h]
    cases hl : locate L x A p.1 with
    | none =>
      dsimp only
      rw [ih hp]
      cases k <;> simp [execute,h,hl]
    | some tw =>
      obtain ⟨T,W⟩ := tw
      dsimp only
      rw [ih (good_update x A pick hp T W),flow_update x A pick hp,flags_update]
      simp only [update,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
        List.cons_append,List.nil_append]
      rfl

theorem run_eq (S : Finset V) :
    run (solver standard) L x A pick S =
      (iterate x A L pick (S,[]) (Fintype.card V)).2.map (Note.record x pick) := by
  rw [agrees x A L pick (p := (S,[])) (by simp [Good])]
  rfl

end ATSP.Runtime.Process.Journal
