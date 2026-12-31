/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Open

/-! # A typed deletion schedule for either path pricing rule

The payload may depend on the chosen walk, the immutable lower flow,
and the two ancestor tests. The recursion updates the same retained
splits and flags as the common deletion routine.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Return.Schedule
open Finset Prices Deletion Rank Local Reach Local.History
open Process (Flow Flags extend extend_spec mark mark_iff)

variable {V : Type} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {A : Finset (Finset V)} {L : List V}
    {π : V → ℚ} {c : DirectedMetric V} {solver : Optimize.Solver}
    {K : Node x Y → Amount V → Prop → Type}

structure Step (K : Node x Y → Amount V → Prop → Type) (ht : Block x Y S T)
    (φ : Amount V) (b : Bool) where
  walk : Process.Walk V
  route : ATSP.Path.Route x T walk.1 walk.2.1 walk.2.2
  entry : K ⟨S,T,ht,walk.1,walk.2.1,walk.2.2,route⟩ φ (b = true)

abbrev Rule (K : Node x Y → Amount V → Prop → Type) :=
  ∀ (S T : Finset V) (ht : Block x Y S T), T ≠ univ →
    ∀ (W : Finset V) (φ : Amount V), Split (level W) (W \ S) x φ → T ⊆ W \ S →
      ∀ b : Bool, Step K ht φ b

structure Result (K : Node x Y → Amount V → Prop → Type)
    (S : Finset V) (φ : Flow V) (ok : Flags V) where
  n : ℕ
  f : Fin n → Node x Y
  F : Control f S
  agree : ∀ W ∈ retained Y S, F.φ W = φ W
  saved : ∀ i, K (f i) (F.lower i) (ok (F.W i) (f i).zone = true ∧ Clear F i)

/-- All unqueried regions have empty active set after termination.
The mandatory upward part is sufficient on them. -/
def finish (ha : Active A Y) (hx : TourFeasible x) (hs : S.Nonempty) (done : S = univ)
    (φ : Flow V) (hr : Ready x Y S φ) (ok : Flags V) : Result K S φ ok := by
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
  refine ⟨0,f,⟨.done f,hs,hx,Fin.elim0,fun i => Fin.elim0 i,ψ,sp⟩,?_,fun i => Fin.elim0 i⟩
  · intro W hw
    exact ite_eq_left (show W ∈ opened A univ by rwa [opened_eq ha])

variable [BoxLP.Order V]

def execute (ha : Active A Y) (correct : Optimize.Correct solver)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (full : ∀ i, i ∈ L)
    (pick : Rule K) (S : Finset V) (hs : S.Nonempty)
    (φ : Flow V) (hr : Ready x Y S φ) (ok : Flags V)
    (k : ℕ) (fuel : Fintype.card V ≤ k + S.card) :
    Result K S φ ok := by
  by_cases done : S = univ
  · exact finish ha hx hs done φ hr ok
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
    refine ⟨tail.n+1,_,prepend (p := p) hs ho F hf,agree,?_⟩
    · intro a
      cases a using Fin.cases with
      | zero =>
        rw [and_iff_left (clear_zero (p := p) hs ho F hf)]
        simp only [Control.lower,prepend,Fin.cons_zero,agree W ho.1]
        exact z.entry
      | succ a =>
        rw [clear_succ (p := p) hs ho F hf a]
        simp only [Control.lower,prepend,Fin.cons_succ,agree W ho.1]
        simpa only [F,mark_iff,and_assoc,Control.lower] using tail.saved a
termination_by k

def run (ha : Active A Y) (correct : Optimize.Correct solver)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (full : ∀ i, i ∈ L)
    (pick : Rule K) (hs : S.Nonempty) :=
  execute ha correct h hx full pick S hs _ (SplitLP.ready correct hx h S)
    (fun _ _ => true) (Fintype.card V) (Nat.le_add_right _ _)

end ATSP.Runtime.Return.Schedule
