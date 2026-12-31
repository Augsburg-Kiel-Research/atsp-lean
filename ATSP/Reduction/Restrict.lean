/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Step

/-! # Restricting fragments to the maximal runs in a vertex set -/

@[expose] public section
namespace ATSP.Reduction

variable {V : Type*} [DecidableEq V] {S T U : Finset V}

def single (x : V) : Piece V := ⟨x,[]⟩

def runs (S : Finset V) (x : V) : List V → List (Piece V)
  | [] => if x ∈ S then [single x] else []
  | y :: ys =>
    let rs := runs S y ys
    if x ∈ S then
      if y ∈ S then attach (single x) rs else single x :: rs
    else rs

def cut (S : Finset V) (ps : List (Piece V)) :=
  ps.flatMap (fun p => runs S p.start p.tail)

theorem cut_cons (S : Finset V) (p : Piece V) (ps : List (Piece V)) :
    cut S (p::ps) = runs S p.start p.tail ++ cut S ps := rfl

theorem runs_head {x : V} (hx : x ∈ S) (xs : List V) :
    ∃ p ps, runs S x xs = p :: ps ∧ p.start = x := by
  cases xs with
  | nil => exact ⟨single x,[],by simp [runs,hx],rfl⟩
  | cons y ys =>
    rw [runs]
    dsimp only
    rw [ite_eq_left hx]
    split
    · cases runs S y ys <;> exact ⟨_,_,rfl,rfl⟩
    · exact ⟨_,_,rfl,rfl⟩

theorem runs_trace (S : Finset V) (x : V) (xs : List V) :
    trace (runs S x xs) = (x::xs).filter (· ∈ S) := by
  induction xs generalizing x with
  | nil => by_cases hx : x ∈ S <;> simp [runs,hx,single,trace,Piece.visits]
  | cons y ys ih =>
    rw [runs,List.filter_cons,← ih y]
    by_cases hx : x ∈ S
    · simp only [hx,↓reduceIte,decide_true]
      split
      · cases runs S y ys <;> simp [attach,trace,single,Piece.visits,Piece.link]
      · simp [trace,single,Piece.visits]
    · simp [hx]

theorem cut_trace (S : Finset V) (ps : List (Piece V)) :
    trace (cut S ps) = (trace ps).filter (· ∈ S) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [cut_cons,trace_append,runs_trace,ih,trace_cons,List.filter_append]
    rfl

theorem cut_within (S : Finset V) (ps : List (Piece V)) : Within S (cut S ps) := by
  intro i hi
  rw [cut_trace,List.mem_filter] at hi
  exact of_decide_eq_true hi.2

theorem cut_covers {ps : List (Piece V)} (hc : Covers U ps) (h : S ⊆ U) :
    Covers S (cut S ps) := by
  intro i hi
  rw [cut_trace,List.mem_filter]
  exact ⟨hc _ (h hi),decide_eq_true hi⟩

theorem runs_within {x : V} {xs : List V} (h : ∀ i ∈ x::xs, i ∈ S) :
    runs S x xs = [⟨x,xs⟩] := by
  induction xs generalizing x with
  | nil => simp [runs,h x List.mem_cons_self,single]
  | cons y ys ih =>
    rw [List.forall_mem_cons] at h
    simp [runs,h.1,h.2 y List.mem_cons_self,ih h.2,attach,single,Piece.link,Piece.visits]

theorem cut_all {ps : List (Piece V)} (h : Within S ps) : cut S ps = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [cut_cons,ih h.tail,runs_within (fun i hi => h i (List.mem_append_left _ hi))]
    rfl

theorem cut_runs (h : S ⊆ U) (x : V) (xs : List V) :
    cut S (runs U x xs) = runs S x xs := by
  induction xs generalizing x with
  | nil => by_cases hx : x ∈ U
           · simp [runs,hx,cut,single]
           · simp [runs,hx,mt (@h x) hx,cut]
  | cons y ys ih =>
    rw [runs,runs]
    dsimp only
    by_cases hx : x ∈ U
    · rw [ite_eq_left hx]
      by_cases hy : y ∈ U
      · obtain ⟨p,ps,hp,hs⟩ := runs_head hy ys
        have hh := ih y
        rw [hp,cut_cons] at hh
        rw [ite_eq_left hy,hp,attach,cut_cons,← hh]
        change runs S x (p.start :: p.tail) ++ _ = _
        rw [runs,hs]
        dsimp only
        by_cases hx' : x ∈ S
        · rw [ite_eq_left hx',ite_eq_left hx']
          by_cases hy' : y ∈ S
          · obtain ⟨q,qs,hq,_⟩ := runs_head hy' p.tail
            rw [ite_eq_left hy',ite_eq_left hy',hq]
            rfl
          · rw [ite_eq_right hy',ite_eq_right hy']; rfl
        · rw [ite_eq_right hx',ite_eq_right hx']
      · rw [ite_eq_right hy,cut_cons,ih]
        by_cases hx' : x ∈ S <;> simp [runs,hx',mt (@h y) hy,single]
    · rw [ite_eq_right hx,ite_eq_right (mt (@h x) hx),ih]

theorem cut_cut (h : S ⊆ U) (ps : List (Piece V)) : cut S (cut U ps) = cut S ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [cut_cons,show ∀ xs ys, cut S (xs++ys) = cut S xs ++ cut S ys by
      intros; simp [cut],cut_runs h,ih,cut_cons]

end ATSP.Reduction
