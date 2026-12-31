/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGraph
public import ATSP.Runtime.EulerGeometry
public import ATSP.Runtime.ReturnRule

/-! # Certifying each walk of the short-rule candidate list -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape.ShortPick
open ATSP.Machine ATSP.Path Process EulerStack
open Process.Journal (PathCode)
open Decision (walk certify)

def arcKey (n : ℕ) : V n × V n ↪ ℕ × ℕ := (vertex n).prodMap (vertex n)

def candidateCode {n : ℕ} {x : Amount (V n)} {T : Finset (V n)}
    (H : Local.Candidate x T) : PathCode := describe (walk H)

def regionKey {n : ℕ} (T : Finset (V n)) : T ↪ ℕ :=
  ⟨fun i => vertex n i.val,fun _ _ h => Subtype.ext ((vertex n).injective h)⟩

private theorem chain {V : Type} (x : Amount V) (s : V) (l : List V) :
    (∀ i ∈ arcs s l, 0 < x i) ↔ (s :: l).IsChain (fun i j => 0 < x (i,j)) := by
  induction l generalizing s with
  | nil => simp [arcs]
  | cons i l ih =>
    change (∀ e ∈ (s,i) :: arcs i l, 0 < x e) ↔ _
    rw [List.forall_mem_cons,ih,List.isChain_cons_cons]

private theorem certified {V : Type} [DecidableEq V] (x : Amount V) (T : Finset V)
    (w : Walk V) :
    (certify x T w).isSome = true ↔ Route x T w.1 w.2.1 w.2.2 := by
  unfold certify
  split <;> simp [*]

private theorem codes_eq {n : ℕ} (x : Amount (V n)) (T : Finset (V n))
    (l : List (Walk (V n))) :
    ((l.filter fun w => (certify x T w).isSome).map describe) =
      (l.filterMap (certify x T)).map candidateCode := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.filter_cons,List.filterMap_cons]
    cases he : certify x T i with
    | none => exact ih
    | some H =>
      have hh : walk H = i := by
        unfold certify at he
        split at he
        · rw [← Option.some.inj he]
          rfl
        contradiction
      simp only [Option.isSome_some,ite_true,List.map_cons,candidateCode,hh]
      exact congrArg (List.cons (describe i)) ih

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {L : ∀ t, List (V (n t))} {x : ∀ t, Amount (V (n t))}
    {T : ∀ t, Finset (V (n t))} {w : ∀ t, Walk (V (n t))}
    {l : ∀ t, List (Walk (V (n t)))}

theorem vertices_time (ht : HasVertices e T) (hl : HasOrder e L) :
    Scan e (fun t => Decision.vertices (T t) (L t)) (fun t => regionKey (T t)) := by
  apply (hl.filter (fun t i => decide (i ∈ T t))
    (HasSet.mem (e := read L e (fun t => vertex (n t))) (a := fun u => vertex (n u.w))
      (s := fun u => T u.w) (i := fun u => u.item) ht.capture (Runs.item _ _ _))).congr
  intro t
  change List.map (vertex (n t)) _ = List.map (regionKey (T t)) (Decision.vertices (T t) (L t))
  dsimp only
  induction L t with
  | nil => rfl
  | cons i l ih =>
    unfold Decision.vertices at *
    by_cases h : i ∈ T t <;> simp only [List.filter_cons,List.filterMap_cons,decide_eq_true_eq,h,ite_false,ite_true,dite_true,dite_false,List.map_cons,ih]
    rfl

theorem certify_time (hx : HasGraph e x) (ht : HasVertices e T)
    (hw : Runs e (fun t => describe (w t))) :
    Runs e (fun t => (certify (x t) (T t) (w t)).isSome) := by
  let ys := fun u => arcs (w u).1 (w u).2.2
  have edges : Scan e ys (fun u => arcKey (n u)) :=
    ((hw.fst.cons hw.snd.snd).zip hw.snd.snd).congr (fun t =>
      arcs_map (vertex (n t)) (w t).1 (w t).2.2)
  have i := Runs.item ys e (fun u => arcKey (n u))
  have pos := edges.forallMem (fun u p => 0 < x u p) ((Runs.const 0).lt
    (flow_time (e := read ys e (fun u => arcKey (n u)))
      (a := fun q => x q.w) (i := fun q => q.item.1) (j := fun q => q.item.2)
      hx.capture i.fst i.snd))
  have nodes : HasOrder e (fun u => (w u).1 :: (w u).2.2) := hw.fst.cons hw.snd.snd
  have last := (Runs.reverse nodes).atIndex (.const 0)
  have stop := last.equal (hw.snd.fst.call (Turing.MultiTapeTM.ComputableInPolyTime.optionSome code))
  have stays := (nodes.toSet (a := fun u => vertex (n u))).subset ht
  apply ((pos.and stop).and stays).congr
  intro t
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,certified,ys,chain,← List.head?_eq_getElem?,List.head?_reverse,
    List.getLast?_map,finish_last,Option.map_some,Option.some.injEq]
  exact ⟨fun h => ⟨⟨h.1.1,(vertex (n t)).injective h.1.2⟩,fun _ hi => h.2 (List.mem_toFinset.mpr hi)⟩,
    fun h => ⟨⟨h.walk.1,congrArg (vertex (n t)) h.walk.2⟩,fun _ hi => h.stays _ (List.mem_toFinset.mp hi)⟩⟩

theorem certified_time (hx : HasGraph e x) (ht : HasVertices e T)
    (hl : Scan e l (fun _ => describe)) :
    Scan e (fun u => (l u).filterMap (certify (x u) (T u))) (fun _ => candidateCode) :=
  (hl.filter (fun u w => (certify (x u) (T u) w).isSome)
    (certify_time (e := read l e (fun _ => describe))
      (x := fun u => x u.w) (T := fun u => T u.w) (w := fun u => u.item)
      hx.capture ht.capture (Runs.item _ _ _))).congr (fun _ => codes_eq _ _ _)

end ATSP.Runtime.OptionTape.ShortPick
