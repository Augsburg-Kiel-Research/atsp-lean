/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionPickerStore

/-! # Computing the next piece of a subdivided pivot -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape.ShortPick
open ATSP.Machine ATSP.Local Decompose
theorem lookup {n : ℕ} (a : Amount (V n)) (i j : V n) :
    EulerPaths.value (EulerPaths.grid (n+1) (Pricing.val (n+1) (vector a)))
      (vertex n i,vertex n j) = a (i,j) := by
  rw [← equiv_val,← equiv_val, EulerPaths.grid_value,equiv_val,equiv_val,val_vector]

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {f : ∀ t, Amount (V (n t))} {T : ∀ t, Finset (V (n t))}
    {v : ∀ t, V (n t)} {L : ∀ t, List (V (n t))}
    {p : ∀ t, Piece (V (n t))} {q : ∀ t, Process.Walk (V (n t))}

theorem candidates_time (hl : HasOrder e L) (hf : HasGraph e f)
    (ht : HasVertices e T) (hv : Runs e (fun t => vertex (n t) (v t))) :
    Scan e (fun t => candidates (L t) (f t) (T t) (v t)) (fun _ => describe) := by
  have hn : Runs e n := hf.fst
  have hc : Runs e (fun t => Fintype.card (V (n t))) :=
    (hn.plus (.const 1)).congr (by simp [V])
  have h : Scan e (fun t => Paths.table (f t) (T t) (v t) (fun _ _ => 0) (L t)
      (Fintype.card (V (n t)))) (fun t => EulerPaths.bindRow (vertex (n t))) := by
    apply (EulerPaths.table_time (EulerPaths.primal_time (hn.plus (.const 1)) hf.snd) ht hv
      (.const ([] : EulerPaths.Matrix ℕ)) hl hc).congr
    intro t
    exact EulerPaths.table_map (f := vertex (n t)) (x := f t) (D := T t)
      (c := fun _ _ => 0) (lookup (f t))
      (packed_mem (vertex (n t)) (T t)) (fun _ _ => rfl) _ _ _
  exact hl.product h

theorem test_time (hf : HasGraph e f) (ht : HasVertices e T)
    (hq : Runs e (fun t => describe (q t))) :
    Runs e (fun t => test (f t) (T t) (q t)) :=
  (ht.mem (i := fun t => (q t).1) hq.fst).compl.conj ((Runs.const 0).lt
    (flow_time (i := fun t => (q t).1) (j := fun t => (q t).2.1) hf hq.fst hq.snd.fst))

theorem accepted_time (hl : HasOrder e L) (hf : HasGraph e f)
    (ht : HasVertices e T) (hv : Runs e (fun t => vertex (n t) (v t))) :
    Scan e (fun t => accepted (L t) (f t) (T t) (v t)) (fun _ => describe) := by
  refine (candidates_time hl hf ht hv).filter (fun t => test (f t) (T t)) ?_
  exact test_time (e := ATSP.Machine.read (fun t => candidates (L t) (f t) (T t) (v t))
    e (fun _ => describe)) (f := fun u => f u.w) (T := fun u => T u.w)
    (q := fun u => u.item) hf.capture ht.capture (Runs.item _ _ _)

theorem has_pick (hl : HasOrder e L) (hf : HasGraph e f)
    (ht : HasVertices e T) (hv : Runs e (fun t => vertex (n t) (v t))) :
    Runs e (fun t => (pick (L t) (f t) (T t) (v t)).isSome) := by
  apply (accepted_time hl hf ht hv).present.congr
  intro t
  simp [pick,accepted]

theorem pick_time (hl : HasOrder e L) (hf : HasGraph e f)
    (ht : HasVertices e T) (hv : Runs e (fun t => vertex (n t) (v t)))
    (he : ∀ t, pick (L t) (f t) (T t) (v t) = some (p t)) :
    Runs e (fun t => encode (p t)) := by
  have hh (t : Ω) : ∃ q, (accepted (L t) (f t) (T t) (v t)).head? = some q ∧
      (⟨q.1,q.2.1,Paths.prune q.2.1 q.2.2⟩ : Piece (V (n t))) = p t := by
    rw [accepted,List.head?_filter]
    exact Option.map_eq_some_iff.mp (he t)
  choose q hq hp using hh
  have h := (accepted_time hl hf ht hv).first (0,0,[]) hq
  apply (h.fst.pair (h.snd.fst.pair (EulerPaths.prune_time h.snd.fst h.snd.snd))).congr
  intro t
  rw [← hp t]
  exact congrArg (fun l => (vertex (n t) (q t).1,vertex (n t) (q t).2.1,l))
    (EulerPaths.prune_map (vertex (n t)) (q t).2.1 (q t).2.2)

end ATSP.Runtime.OptionTape.ShortPick
