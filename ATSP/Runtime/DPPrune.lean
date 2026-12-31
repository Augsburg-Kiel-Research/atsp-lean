/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.DPRecords
public import ATSP.Machine.Argmax

/-! # First-minimum selection and reconstruction of the retained witnesses -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.DP
open ATSP.Reduction ATSP.Machine

variable {m : ℕ}

theorem first_min (c : DirectedMetric (Fin m)) (k : State (Fin m))
    (l : List (Entry (Fin m))) :
    (l.filter (fun v => decide (v.Fits k))).argmax (fun v => -bill c v.walks) =
      winner c k l := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.filter_cons,winner]
    by_cases h : v.Fits k
    · rw [ite_eq_left (decide_eq_true h),ite_eq_left h,List.argmax_cons,ih]
      cases winner c k l with
      | none => rfl
      | some a =>
        dsimp only
        simp only [neg_le_neg_iff,lt_iff_not_ge,ite_not]
    · rw [ite_eq_right (by simpa using h),ite_eq_right h,ih]

variable {Ω : Type*} {R A : Type} [Code R] [Code A] {e : Ω → R} {n : Ω → ℕ}
    {c : ∀ x, DirectedMetric (Fin (n x))}
    {k : ∀ x, State (Fin (n x))} {l : ∀ x, List (Entry (Fin (n x)))}
    {keys : ∀ x, List (State (Fin (n x)))}

theorem winner_time (hn : Runs e n) (hc : Runs e (fun x => MetricTape.entries (c x)))
    (hk : Runs e (fun x => key (k x))) (hl : Scan e l (fun _ => row)) :
    Runs e (fun x => (winner (c x) (k x) (l x)).map row) := by
  have yes := hl.filter (fun x v => decide (v.Fits (k x)))
    (passes (Runs.item l e (fun _ => row)) hk.capture)
  apply (yes.maxRecord (fun x v => -bill (c x) v.walks)
    (cost_time hn.capture hc.capture (Runs.item _ _ _)).neg).congr
  intro x
  rw [first_min]

theorem option_list [Inhabited A] [DecidableEq A] {v : Ω → Option A} (h : Runs e v) :
    Runs e (fun x => (v x).toList) := by
  apply ((h.equal (.const none)).branch (.const []) (h.getD (.const default)).single).congr
  intro x
  cases v x <;> simp

theorem filter_winners (c : DirectedMetric (Fin m)) (keys : List (State (Fin m)))
    (l : List (Entry (Fin m))) :
    (keys.flatMap (fun k => ((winner c k l).map row).toList)) =
    (keys.filterMap (fun k => winner c k l)).map row := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    rw [List.flatMap_cons,ih,List.filterMap_cons]
    cases winner c k l <;> rfl

theorem prune_time (hn : Runs e n) (hc : Runs e (fun x => MetricTape.entries (c x)))
    (hk : Scan e keys (fun _ => key)) (hl : Scan e l (fun _ => row)) :
    Scan e (fun x => prune (c x) (keys x) (l x)) (fun _ => row) := by
  have hw : Scan e (fun x => (keys x).filterMap fun k => winner (c x) k (l x)) (fun _ => row) :=
    (hk.flatMap (fun x k => ((winner (c x) k (l x)).map row).toList)
      (option_list (winner_time hn.capture hc.capture (Runs.item keys e (fun _ => key))
        (l := fun u : Cursor keys => l u.w) (Runs.capture hl)))).congr fun _ => filter_winners _ _ _
  exact hw.mapTo (fun _ => Entry.slim) (fun _ => row)
    (slim_entry (Runs.item _ _ _))

def readPath (s t : ℕ) (fallback : List ℕ) (w : Option Row) : List ℕ :=
  let ps := (w.getD default).2
  if ps.length = 1 then shortcut s t (ps.headD default).2 else fallback

theorem short_eq (s t : Fin m) (l : List (Fin m)) :
    shortcut s.val t.val (l.map Fin.val) = (shortcut s t l).map Fin.val := by
  rw [shortcut,shortcut,List.filter_map,List.dedup_map_of_injective Fin.val_injective]
  simp [Function.comp_def,Fin.val_inj]

theorem readPath_eq (s t : Fin m) (l : List (Fin m)) (w : Option (Entry (Fin m))) :
    readPath s.val t.val (l.map Fin.val) (w.map row) = (extract s t l w).map Fin.val := by
  rcases w with _|⟨g,_|⟨p,_|⟨q,qs⟩⟩⟩
  · rfl
  · rfl
  · exact short_eq s t p.tail
  · rfl

theorem extract_time {s t : ∀ x, Fin (n x)} {xs : ∀ x, List (Fin (n x))}
    {w : ∀ x, Option (Entry (Fin (n x)))}
    (hs : Runs e (fun x => (s x).val)) (ht : Runs e (fun x => (t x).val))
    (hx : Runs e (fun x => (xs x).map Fin.val)) (hw : Runs e (fun x => (w x).map row)) :
    Runs e (fun x => (extract (s x) (t x) (xs x) (w x)).map Fin.val) := by
  have ps := (hw.getD (.const default)).snd
  have path := (ps.headD (.const default)).snd
  have filt := path.keep (fun x i => decide (i ≠ (s x).val ∧ i ≠ (t x).val))
    (by
      have h := Runs.item (fun x => (((w x).map row).getD default).2.headD default |>.2)
        e (fun _ z => z)
      exact (h.equal hs.capture).compl.conj (h.equal ht.capture).compl)
  exact ((ps.count.equal (.const 1)).branch filt.dedup hx).congr
    fun _ => readPath_eq _ _ _ _

end ATSP.Runtime.DP
