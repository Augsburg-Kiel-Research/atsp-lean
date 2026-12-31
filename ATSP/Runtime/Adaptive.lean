/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Open

/-! # Correctness of the adaptive deletion procedure

This procedure takes the local walk picker as an argument. The output
records use exactly the splits, regions and ordered walks of one common
schedule, including the two orientation tests at strict ancestors.
-/

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Process
open Finset Prices Deletion Rank Local Reach Local.History

variable {V : Type} [DecidableEq V] [Fintype V] [BoxLP.Order V] {B S : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {A : Finset (Finset V)}
    {π : V → ℚ} {c : DirectedMetric V} {solver : Optimize.Solver}
    {P : Node x Y → Amount V → Prop → Prop} {pick : Picker V} {L : List V}

theorem execute_spec (ha : Active A Y) (correct : Optimize.Correct solver)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (full : ∀ i, i ∈ L)
    (pick_spec : Meets x Y P pick) (S : Finset V) (hs : S.Nonempty)
    (φ : Flow V) (hr : Ready x Y S φ) (ok : Flags V)
    (k : ℕ) (fuel : Fintype.card V ≤ k + S.card) :
    ∃ (n : ℕ) (f : Fin n → Node x Y) (F : Control f S),
      (∀ W ∈ retained Y S, F.φ W = φ W) ∧
      (∀ i, P (f i) (F.lower i) (ok (F.W i) (f i).zone = true ∧ Clear F i)) ∧
      execute solver L x A pick k S φ ok = records F := by
  classical
  by_cases done : S = univ
  · subst S
    let f : Fin 0 → Node x Y := Fin.elim0
    have sc : Schedule x Y univ f := .done f
    obtain ⟨p,hp⟩ := sc.splits h hx
    let ψ (W) := if W ∈ retained Y univ then φ W else p W
    have sp (W) : Split (level W) (ActiveSet f W) x (ψ W) := by
      unfold ψ
      split
      next hw =>
        have q := hr W hw
        exact ⟨q.nonneg,q.le,q.increasing,q.decreasing,fun _ hv => by
          obtain ⟨_,i,_⟩ := mem_filter.mp hv
          exact Fin.elim0 i⟩
      next => exact (hp W).1
    refine ⟨0,f,⟨sc,hs,hx,Fin.elim0,fun i => Fin.elim0 i,ψ,sp⟩,
      fun _ hw => ite_eq_left hw,fun i => Fin.elim0 i,?_⟩
    cases k <;> simp [execute,records]
  obtain ⟨T,W,loc,ht,ho⟩ := locate_spec full ha h done
  have proper : T ≠ univ := by
    obtain ⟨v,hv⟩ := hs
    exact fun eq => disjoint_left.mp ht.disjoint (eq.symm ▸ mem_univ v) hv
  have sub : T ⊆ W \ S := fun _ hv =>
    mem_sdiff.mpr ⟨ho.2.1 hv,disjoint_left.mp ht.disjoint hv⟩
  obtain ⟨i,j,l,eq,r,good⟩ := pick_spec S T ht proper W (φ W) (hr W ho.1) sub (ok W T)
  let p : Node x Y := ⟨S,T,ht,i,j,l,r⟩
  have step : S ⊂ p.next := p.progress
  obtain ⟨hψ,ext⟩ := extend_spec ha correct h hx step.1 hr
  have lt := card_lt_card step
  have bound := card_le_univ p.next
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨n,f,F,earlier,all,eqs⟩ := execute_spec ha correct h hx full pick_spec
      p.next (hs.mono step.1) _ hψ (mark x (φ W) W T ok) k (by omega)
    have agree (D) (hd : D ∈ retained Y S) : F.φ D = φ D :=
      (earlier D (retained_mono Y step.1 hd)).trans (ext D hd)
    have hf : Ready x Y p.prior F.φ := by
      intro D hd
      rw [agree D hd]
      exact hr D hd
    refine ⟨n+1,_,prepend (p := p) hs ho F hf,agree,?_,?_⟩
    · intro a
      cases a using Fin.cases with
      | zero =>
        rw [and_iff_left (clear_zero (p := p) hs ho F hf)]
        simp only [Control.lower,prepend,Fin.cons_zero,agree W ho.1]
        exact good
      | succ a =>
        rw [clear_succ (p := p) hs ho F hf a]
        simp only [Control.lower,prepend,Fin.cons_succ,agree W ho.1]
        simpa only [mark_iff,and_assoc,Control.lower] using all a
    · rw [records_prepend,agree W ho.1,execute,ite_eq_right done,loc]
      simp only [eq]
      exact congrArg (List.cons _) eqs
termination_by k

theorem run_spec (ha : Active A Y) (correct : Optimize.Correct solver)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (full : ∀ i, i ∈ L)
    (pick_spec : Meets x Y P pick) (hs : S.Nonempty) :
    ∃ (n : ℕ) (f : Fin n → Node x Y) (F : Control f S),
      run solver L x A pick S = records F ∧ (∀ i, P (f i) (F.lower i) (Clear F i)) ∧
      n + S.card ≤ Fintype.card V := by
  obtain ⟨n,f,F,_,all,eq⟩ := execute_spec ha correct h hx full pick_spec S hs _
    (SplitLP.ready correct hx h S) (fun _ _ => true) (Fintype.card V) (Nat.le_add_right _ _)
  exact ⟨n,f,F,eq,fun i => by simpa using all i,F.schedule.size⟩

end ATSP.Runtime.Process
