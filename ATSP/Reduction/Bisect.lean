/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Restrict

/-! # A binary cut partitions both path profiles -/

@[expose] public section
namespace ATSP.Reduction

variable {V : Type*} {p q : Piece V} {ps qs : List (Piece V)}

theorem Join.extend (h : Join (p::ps) (q::qs)) (x : V) :
    Join ((single x).link p :: ps) ((single x).link q :: qs) := by
  cases h with
  | keep _ hh => exact .keep _ hh
  | fuse _ hh => exact .fuse ((single x).link _) hh

theorem Join.intervals {l : List V} (h : Join ps qs) (hi : Intervals l qs) :
    Intervals l ps := by
  induction h with
  | nil => simp [Intervals]
  | keep p _ ih =>
    rw [Intervals,List.forall_mem_cons] at hi ⊢
    exact ⟨hi.1,ih hi.2⟩
  | @fuse p ps q qs _ ih =>
    rw [Intervals,List.forall_mem_cons,Piece.visits_link] at hi
    rw [Intervals,List.forall_mem_cons]
    refine ⟨List.infix_append_left.trans hi.1,ih ?_⟩
    rw [Intervals,List.forall_mem_cons]
    exact ⟨List.infix_append_right.trans hi.1,hi.2⟩

theorem Split.intervals {l : List V} {xs ys : List (Piece V)}
    (h : Split ps xs ys) (hi : Intervals l ps) : Intervals l xs ∧ Intervals l ys := by
  obtain ⟨_,hp,hj⟩ := h
  have hh := hj.intervals hi
  exact ⟨fun p hm => hh p (hp.mem_iff.mpr (List.mem_append_left _ hm)),
    fun p hm => hh p (hp.mem_iff.mpr (List.mem_append_right _ hm))⟩

variable [DecidableEq V] {S T U : Finset V}

theorem runs_split (hd : Disjoint S T) {x : V} (hx : x ∈ S) (xs : List V)
    (hu : ∀ i ∈ xs, i ∈ S ∨ i ∈ T) :
    ∃ r rs zs, runs S x xs = r::rs ∧ zs.Perm (rs ++ runs T x xs) ∧
      Join (r::zs) [⟨x,xs⟩] := by
  induction xs generalizing S T x with
  | nil =>
    have hn := Finset.disjoint_left.mp hd hx
    refine ⟨single x,[],[],by simp [runs,hx],?_,.keep _ .nil⟩
    simp [runs,hn]
  | cons y ys ih =>
    have hn := Finset.disjoint_left.mp hd hx
    rw [List.forall_mem_cons] at hu
    rw [runs,runs]
    dsimp only
    rw [ite_eq_left hx,ite_eq_right hn]
    rcases hu.1 with hy|hy
    · obtain ⟨r,rs,zs,hr,hz,hj⟩ := ih hd hy hu.2
      rw [ite_eq_left hy,hr]
      exact ⟨_,_,_,rfl,hz,hj.extend x⟩
    · obtain ⟨r,rs,zs,hr,hz,hj⟩ :=
        ih hd.symm hy (fun i hi => (hu.2 i hi).symm)
      rw [ite_eq_right (Finset.disjoint_left.mp hd.symm hy),hr]
      refine ⟨single x,_,r::zs,rfl,?_,.fuse _ hj⟩
      exact ((hz.cons r).trans (List.perm_append_comm (l₁ := r::rs)))

theorem split_runs (hd : Disjoint S T) {x : V} {xs : List V}
    (hu : ∀ i ∈ x::xs, i ∈ S ∨ i ∈ T) :
    Split [⟨x,xs⟩] (runs S x xs) (runs T x xs) := by
  rw [List.forall_mem_cons] at hu
  rcases hu.1 with h|h
  · obtain ⟨r,rs,zs,hr,hz,hj⟩ := runs_split hd h _ hu.2
    rw [hr]
    exact ⟨_,hz.cons r,hj⟩
  · obtain ⟨r,rs,zs,hr,hz,hj⟩ :=
      runs_split hd.symm h xs (fun i hi => (hu.2 i hi).symm)
    rw [hr]
    exact ⟨_,(hz.cons r).trans (List.perm_append_comm (l₁ := r::rs)),hj⟩

theorem split_cut (hd : Disjoint S T) (hu : S ∪ T = U) (hw : Within U ps) :
    Split ps (cut S ps) (cut T ps) := by
  induction ps with
  | nil => exact ⟨[],List.Perm.refl _,Join.nil⟩
  | cons p ps ih =>
    have hh : ∀ i ∈ p.start::p.tail, i ∈ S ∨ i ∈ T := by
      intro i hi
      apply Finset.mem_union.mp
      rw [hu]
      exact hw _ (List.mem_append_left _ hi)
    obtain ⟨ys,hy,h₁⟩ := split_runs hd hh
    obtain ⟨zs,hz,h₂⟩ := ih hw.tail
    refine ⟨ys++zs,?_,h₁.append h₂⟩
    apply (hy.append hz).trans
    rw [cut_cons,cut_cons,List.append_assoc,List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _

end ATSP.Reduction
