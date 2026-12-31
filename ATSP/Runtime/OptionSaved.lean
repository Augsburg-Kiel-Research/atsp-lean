/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnSchedule

/-! # Invariants of the witnesses retained by a return schedule -/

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

abbrev Invariant (K : Node x Y → Amount V → Prop → Type) :=
  ∀ {g : Node x Y} {φ : Amount V} {a : Prop}, K g φ a → Prop

def Preserved (H : Invariant K) (pick : Rule K) : Prop :=
  ∀ S T ht proper W φ sp sub b, H (pick S T ht proper W φ sp sub b).entry

def AllSaved (H : Invariant K) {φ : Flow V} {ok : Flags V}
    (z : Result K S φ ok) := ∀ i, H (z.saved i)

omit [DecidableEq V] [Fintype V] in
theorem pull {g g' : Node x Y} {a b : Prop} {φ ψ : Amount V}
    {v : K g φ a} {h : K g' ψ b = K g φ a}
    (H : Invariant K) (hg : g = g') (hf : φ = ψ) (hc : a = b) (hv : H v) :
    H (h.mpr v) := by
  subst g'
  subst ψ
  subst b
  exact hv

omit [DecidableEq V] [Fintype V] in
theorem push {g g' : Node x Y} {a b : Prop} {φ ψ : Amount V}
    {v : K g φ a} {h : K g φ a = K g' ψ b}
    (H : Invariant K) (hg : g = g') (hf : φ = ψ) (hc : a = b) (hv : H v) :
    H (h.mp v) := by
  subst g'
  subst ψ
  subst b
  exact hv

variable [BoxLP.Order V]


theorem saved_of_execute (ha : Active A Y) (correct : Optimize.Correct solver)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (full : ∀ i, i ∈ L)
    (pick : Rule K) (H : Invariant K) (hp : Preserved H pick)
    (S : Finset V) (hs : S.Nonempty)
    (φ : Flow V) (hr : Ready x Y S φ) (ok : Flags V)
    (k : ℕ) (fuel : Fintype.card V ≤ k + S.card) :
    AllSaved H (execute ha correct h hx full pick S hs φ hr ok k fuel) := by
  induction k generalizing S φ ok with
  | zero =>
    have done : S = univ := eq_univ_of_card S (le_antisymm (card_le_univ _) (by simpa using fuel))
    subst S
    erw [execute.eq_def ha correct h hx full pick _ hs φ hr ok _ fuel]
    simp only [↓reduceDIte]
    intro i
    exact Fin.elim0 i
  | succ k ih =>
    erw [execute.eq_def ha correct h hx full pick _ hs φ hr ok _ fuel]
    split
    · next done =>
      subst S
      intro i
      exact Fin.elim0 i
    · extract_lets loc present tw T W eq legal ht ho proper sub z p step ext lt bound
      have fuel' : Fintype.card V ≤ k + p.next.card := by omega
      let tail := execute ha correct h hx full pick p.next (hs.mono step.1)
        _ ext.1 (mark x (φ W) W T ok) k fuel'
      let F := tail.F
      have agree (D) (hd : D ∈ retained Y S) : F.φ D = φ D :=
        (tail.agree D (retained_mono Y step.1 hd)).trans (ext.2 D hd)
      have hf : Ready x Y p.prior F.φ := by
        intro D hd
        rw [agree D hd]
        exact hr D hd
      intro i
      cases i using Fin.cases
      · dsimp only [Nat.casesAuxOn,Fin.cases_zero]
        refine pull (K := K) H rfl rfl ?_ ?_
        · exact propext (and_iff_left (clear_zero (p := p) hs ho F hf)).symm
        · refine pull (K := K) H rfl ?_ rfl ?_
          · exact (agree W ho.1).symm
          · exact hp S T ht proper W (φ W) (hr W ho.1) sub (ok W T)
      · next i =>
        dsimp only [Nat.casesAuxOn,Fin.cases_succ]
        refine pull (K := K) H rfl rfl ?_ ?_
        · exact propext (and_congr_right (fun _ => (clear_succ (p := p) hs ho F hf i).symm))
        · refine pull (K := K) H rfl rfl ?_ ?_
          · dsimp only [prepend,Fin.cons_succ]
            rw [agree W ho.1]
            rfl
          · dsimp only [id]
            refine push (K := K) H rfl rfl ?_ ?_
            · simp only [mark_iff,and_assoc]
            · exact ih p.next (hs.mono step.1) _ ext.1 (mark x (φ W) W T ok) fuel' i


theorem saved_of_run (ha : Active A Y) (correct : Optimize.Correct solver)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (full : ∀ i, i ∈ L)
    (pick : Rule K) (H : Invariant K) (hp : Preserved H pick) (hs : S.Nonempty) :
    AllSaved H (run ha correct h hx full pick hs) :=
  saved_of_execute ha correct h hx full pick H hp S hs _ (SplitLP.ready correct hx h S)
    (fun _ _ => true) (Fintype.card V) (Nat.le_add_right _ _)

end ATSP.Runtime.Return.Schedule
