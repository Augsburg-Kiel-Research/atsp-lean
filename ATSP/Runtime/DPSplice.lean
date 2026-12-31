/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.DPStates

/-! # Interleaving bounded families of directed walks on the machine -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.DP
open ATSP.Reduction ATSP.Machine

variable {Ω : Type*} {R A : Type} [Code R] [Code A] {e : Ω → R} {n : Ω → ℕ}
    {B : ℕ}

section
variable [Inhabited A]

/-- At fixed width we can enumerate position permutations once and for all,
including repeated results when several input walks coincide. -/
def permute (xs : List A) (k : ℕ) :=
  (List.range k).permutations.map (List.map fun i => xs[i]?.getD default)

omit [Code A] in
theorem permute_eq (xs : List A) : permute xs xs.length = xs.permutations := by
  rw [permute,List.map_permutations]
  apply congrArg List.permutations
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simp [hi]

theorem permute_time {l : Ω → List A} (hl : Runs e l) (hb : ∀ x, (l x).length ≤ B) :
    Runs e (fun x => (l x).permutations) := by
  apply (dispatch hl.count (fun x k => permute (l x) k) ?_ hb).congr
  · exact fun _ => permute_eq _
  intro k
  exact Runs.mapConst (List.range k).permutations fun is _ =>
    Runs.mapConst is fun i _ => (hl.atIndex (.const i)).getD (.const default)

end

def connect (p : Leg) (l : List Leg) : List Leg :=
  if l = [] then [p] else
    let q := l.headD default
    (p.1,p.2 ++ q.1::q.2) :: l.tail

def glue : ℕ → List Leg → List (List Leg)
  | 0,_ => [[]]
  | b+1,l =>
    if l = [] then [[]] else
      let p := l.headD default
      (glue b l.tail).flatMap fun qs => [p::qs,connect p qs]

theorem connect_eq {m : ℕ} (p : Piece (Fin m)) (l : List (Piece (Fin m))) :
    connect (leg p) (l.map leg) = (attach p l).map leg := by
  cases l <;> simp [connect,leg,attach,Piece.link,Piece.visits]

theorem glue_eq {m : ℕ} (l : List (Piece (Fin m))) (hb : l.length ≤ B) :
    glue B (l.map leg) = (joins l).map (List.map leg) := by
  induction B generalizing l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [this]; rfl
  | succ b ih =>
    cases l with
    | nil => simp [glue,joins]
    | cons p l =>
      have hh := ih l (Nat.le_of_succ_le_succ hb)
      simp only [glue,List.map_cons,List.cons_ne_nil,ite_false,List.headD_cons,List.tail_cons,
        hh,List.flatMap_map,connect_eq,joins,List.map_flatMap,List.map_nil]

theorem connect_time {p : Ω → Leg} {l : Ω → List Leg}
    (hp : Runs e p) (hl : Runs e l) : Runs e (fun x => connect (p x) (l x)) := by
  have hq := hl.headD (.const default)
  exact (hl.equal (.const [])).branch hp.single
    ((hp.fst.pair (hp.snd.append (hq.fst.cons hq.snd))).cons hl.tail)

theorem glue_time {l : Ω → List Leg} (hl : Runs e l) (b : ℕ) :
    Runs e (fun x => glue b (l x)) := by
  induction b generalizing l with
  | zero => exact .const [[]]
  | succ b ih =>
    have hp := hl.headD (.const default)
    have h := ih (l := fun x => (l x).tail) hl.tail
    refine (hl.equal (.const [])).branch (.const [[]])
      (h.selectMany (fun x qs => [(l x).headD default :: qs,connect ((l x).headD default) qs]) ?_)
    exact (hp.capture.cons Runs.slot).cons (connect_time hp.capture Runs.slot).single

variable {a d : ∀ x, Entry (Fin (n x))} {old : ∀ x, List (Entry (Fin (n x)))}

theorem graft_time (ha : Runs e (fun x => row (a x))) (hd : Runs e (fun x => row (d x)))
    (hw : ∀ x, (a x).walks.length + (d x).walks.length ≤ B) :
    Scan e (fun x => graft (a x) (d x)) (fun _ => row) := by
  let ws := fun x => (a x).walks ++ (d x).walks
  have hw' (x) : (ws x).length ≤ B := by rw [List.length_append]; exact hw x
  have hp : Scan e (fun x => (ws x).permutations) (fun _ => List.map leg) :=
    (permute_time ((ha.snd.append hd.snd).congr
      (f' := fun x => (ws x).map leg) (fun _ => List.map_append.symm))
      (fun x => le_trans (List.length_map _).le (hw' x))).congr
      fun _ => (List.map_permutations _ _).symm
  have hj : Scan e (fun x => splices (a x).walks (d x).walks) (fun _ => List.map leg) :=
    hp.bind (fun _ => joins) (fun _ => List.map leg) (by
      have hi := Runs.item (fun x => (ws x).permutations) e (fun _ => List.map leg)
      exact (glue_time hi B).congr fun u =>
        glue_eq _ ((List.mem_permutations.mp u.mem).length_eq.le.trans (hw' u.w)))
  have ha' : HasSet e (fun x => label (n x)) (fun x => (a x).group) := ha.fst
  have hg := ha'.union (t := fun x => (d x).group) hd.fst
  exact hj.mapTo (fun x ps => Entry.mk ((a x).group ∪ (d x).group) ps) (fun _ => row)
    (hg.capture.pair (Runs.item _ _ _))

theorem layer_time (ht : Scan e old (fun _ => row))
    (hw : ∀ x, ∀ v ∈ old x, v.walks.length ≤ B) :
    Scan e (fun x => layer (old x)) (fun _ => row) := by
  refine ht.bind (fun x a => (old x).flatMap (graft a)) (fun _ => row) ?_
  have hi := Runs.item old e (fun _ => row)
  have ht' : Scan (read old e (fun _ => row)) (fun u => old u.w) (fun _ => row) :=
    Runs.capture ht
  refine ht'.bind (fun u => graft u.item) (fun _ => row) ?_
  have hj := Runs.item (fun u : Cursor old => old u.w) (read old e (fun _ => row))
    (fun _ => row)
  exact graft_time hi.capture hj (fun u => Nat.add_le_add (hw _ _ u.w.mem) (hw _ _ u.mem))

end ATSP.Runtime.DP
