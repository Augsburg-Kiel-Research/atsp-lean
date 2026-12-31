/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.RetainWalk

/-! # Execution with typed deletion records

A run computes the schedule and the common split itself. At each step
the stored entry and the change to the visited set come from the same
call. The ordinary deletion algorithm occurs only in a proof field.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
@[expose] public section
namespace ATSP.Runtime.Retain
open Finset Prices Deletion Rank Local Reach Local.History
open Process (Record Flow Flags extend extend_spec mark mark_iff records records_prepend)

variable {V : Type} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {A : Finset (Finset V)} {L : List V}
    {π : V → ℚ} {c : DirectedMetric V} {solver : Optimize.Solver} {P : Picker V}

structure Checked (P : Picker V) (g : Node x Y) (φ : Amount V) (clear : Prop) where
  entry : Entry g φ clear
  exact_call : ∀ b : Bool, (clear ↔ b = true) →
    P g.prior g.zone φ b = ((g.i,g.j,g.l),entry.tag)

structure Result (P : Picker V) (x : Amount V) (Y : Shore B → ℚ)
    (S : Finset V) (φ : Flow V) (ok : Flags V) (expected : List (Record V)) where
  n : ℕ
  f : Fin n → Node x Y
  F : Control f S
  agree : ∀ W ∈ retained Y S, F.φ W = φ W
  saved : ∀ i, Checked P (f i) (F.lower i) (ok (F.W i) (f i).zone = true ∧ Clear F i)
  trace : expected = records F

/-- All unqueried regions have empty active set after termination.
The mandatory upward part is sufficient on them. -/
def finish (ha : Active A Y) (hx : TourFeasible x) (hs : S.Nonempty) (done : S = univ)
    (φ : Flow V) (hr : Ready x Y S φ) (ok : Flags V) {out : List (Record V)}
    (he : out = []) : Result P x Y S φ ok out := by
  subst S
  let f : Fin 0 → Node x Y := Fin.elim0
  let ψ := fun W => if W ∈ opened A univ then φ W else up (level W) x
  have sp (W) : Split (level W) (ActiveSet f W) x (ψ W) := by
    have void : ∀ i, i ∈ ActiveSet f W → False := by
      classical
      intro _ hv
      obtain ⟨_,i,_⟩ := mem_filter.mp hv
      exact Fin.elim0 i
    unfold ψ
    rw [opened_eq ha]
    split
    next hw =>
      have q := hr W hw
      exact ⟨q.nonneg,q.le,q.increasing,q.decreasing,fun i hi => (void i hi).elim⟩
    next =>
      refine ⟨fun e => ?_,fun e => ?_,fun _ _ lt => ite_eq_left lt,
        fun _ _ lt => ite_eq_right lt.not_gt,fun i hi => (void i hi).elim⟩
      · unfold up
        split
        · exact hx.nonneg _
        · exact le_rfl
      · unfold up
        split
        · exact le_rfl
        · exact hx.nonneg _
  refine ⟨0,f,⟨.done f,hs,hx,Fin.elim0,fun i => Fin.elim0 i,ψ,sp⟩,?_,fun i => Fin.elim0 i,?_⟩
  · intro W hw
    exact ite_eq_left (show W ∈ opened A univ by rwa [opened_eq ha])
  · simp [he,records]

variable [BoxLP.Order V]

def execute (ha : Active A Y) (correct : Optimize.Correct solver)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (full : ∀ i, i ∈ L)
    (pick : Rule x Y P) (S : Finset V) (hs : S.Nonempty)
    (φ : Flow V) (hr : Ready x Y S φ) (ok : Flags V)
    (k : ℕ) (fuel : Fintype.card V ≤ k + S.card) :
    Result P x Y S φ ok (Process.execute solver L x A (erase P) k S φ ok) := by
  by_cases done : S = univ
  · exact finish ha hx hs done φ hr ok (by cases k <;> simp [Process.execute,done])
  have loc := locate_spec full ha h done
  have present : (locate L x A S).isSome := by
    obtain ⟨_,_,eq,_⟩ := loc
    rw [eq]
    rfl
  let tw := (locate L x A S).get present
  let T := tw.1
  let W := tw.2
  have eq : locate L x A S = some (T,W) := (Option.some_get present).symm
  have legal : Block x Y S T ∧ Owner Y S T W := by
    obtain ⟨t,w,e,h⟩ := loc
    obtain ⟨ht,hw⟩ := Prod.mk.inj (Option.some.inj (eq.symm.trans e))
    rw [ht,hw]
    exact h
  have ht := legal.1
  have ho := legal.2
  have proper : T ≠ univ := by
    obtain ⟨v,hv⟩ := hs
    exact fun e => disjoint_left.mp ht.disjoint (e.symm ▸ mem_univ v) hv
  have sub : T ⊆ W \ S := fun _ hv =>
    mem_sdiff.mpr ⟨ho.2.1 hv,disjoint_left.mp ht.disjoint hv⟩
  let z := pick S T ht proper W (φ W) (hr W ho.1) sub (ok W T)
  let p : Node x Y := ⟨S,T,ht,z.walk.1,z.walk.2.1,z.walk.2.2,z.route⟩
  have step : S ⊂ p.next := p.progress
  have ext := extend_spec ha correct h hx step.1 hr
  have lt := card_lt_card step
  have bound := card_le_univ p.next
  cases k with
  | zero => omega
  | succ k =>
    let tail := execute ha correct h hx full pick p.next (hs.mono step.1)
      _ ext.1 (mark x (φ W) W T ok) k (by omega)
    let F := tail.F
    have agree (D) (hd : D ∈ retained Y S) : F.φ D = φ D :=
      (tail.agree D (retained_mono Y step.1 hd)).trans (ext.2 D hd)
    have hf : Ready x Y p.prior F.φ := by
      intro D hd
      rw [agree D hd]
      exact hr D hd
    refine ⟨tail.n+1,_,prepend (p := p) hs ho F hf,agree,?_,?_⟩
    · intro a
      cases a using Fin.cases with
      | zero =>
        rw [and_iff_left (clear_zero (p := p) hs ho F hf)]
        simp only [Control.lower,prepend,Fin.cons_zero,agree W ho.1]
        refine ⟨z.entry,fun b hb => ?_⟩
        have be : b = ok W T := Bool.eq_iff_iff.mpr hb.symm
        subst b
        exact z.recorded.symm
      | succ a =>
        rw [clear_succ (p := p) hs ho F hf a]
        simp only [Control.lower,prepend,Fin.cons_succ,agree W ho.1]
        simpa only [F,mark_iff,and_assoc,Control.lower] using tail.saved a
    · have walk : erase P S T (φ W) (ok W T) = z.walk := congrArg Prod.fst z.recorded.symm
      rw [records_prepend,agree W ho.1,Process.execute,ite_eq_right done,eq]
      simp only [walk]
      exact congrArg (List.cons _) tail.trace
termination_by k

def run (ha : Active A Y) (correct : Optimize.Correct solver)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (full : ∀ i, i ∈ L)
    (pick : Rule x Y P) (hs : S.Nonempty) :=
  execute ha correct h hx full pick S hs _ (SplitLP.ready correct hx h S)
    (fun _ _ => true) (Fintype.card V) (Nat.le_add_right _ _)

end ATSP.Runtime.Retain
