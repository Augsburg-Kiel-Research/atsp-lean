/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnSchedule
public import ATSP.Runtime.ReturnBaseline

/-! # Projecting a typed path schedule to the polynomial deletion process -/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.Return.Schedule
open Finset ATSP.Path Prices Deletion Rank Local Reach
open Process (Flow Flags extend extend_spec mark records)

variable {V : Type} [DecidableEq V] [Fintype V] {B S : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {A : Finset (Finset V)} {L : List V}
    {π : V → ℚ} {c : DirectedMetric V} {solver : Optimize.Solver}
    {K : Node x Y → Amount V → Prop → Type}

def Projects (pick : Rule K) (raw : Process.Picker V) : Prop :=
  ∀ (S T : Finset V) (ht : Block x Y S T) (proper : T ≠ univ)
      (W : Finset V) (φ : Amount V) (hp : Split (level W) (W \ S) x φ)
      (sub : T ⊆ W \ S) (b : Bool),
    raw S T φ b = (pick S T ht proper W φ hp sub b).walk

def ordinary (vs : List V) (x : Amount V) (edge : V → V → ℚ)
    (shores : List (Finset V)) (r : V) : Process.Picker V :=
  fun S T _ _ => baseline vs x edge shores S T r

theorem ordinary_projects {shores : List (Finset V)} {edge : V → V → ℚ}
    (full : ∀ i, i ∈ L) (ha : Active shores.toFinset Y) (he : edge = toll Y)
    (h : System 0 (arcCost c) x Y π) (r : V) :
    Projects (ordinaryRule full ha he h r) (ordinary L x edge shores r) :=
  fun _ _ _ _ _ _ _ _ _ => rfl

variable [BoxLP.Order V] {pick : Rule K} {raw : Process.Picker V}

theorem trace (ha : Active A Y) (correct : Optimize.Correct solver)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (full : ∀ i, i ∈ L)
    (hp : Projects pick raw) (S : Finset V) (hs : S.Nonempty)
    (φ : Flow V) (hr : Ready x Y S φ) (ok : Flags V)
    (n : ℕ) (fuel : Fintype.card V ≤ n + S.card) :
    records (execute ha correct h hx full pick S hs φ hr ok n fuel).F =
      Process.execute solver L x A raw n S φ ok := by
  induction n generalizing S φ ok with
  | zero =>
    have done : S = univ := eq_univ_of_card S (by
      rw [Nat.zero_add] at fuel
      exact le_antisymm (card_le_univ S) fuel)
    subst S
    rw [execute.eq_def ha correct h hx full pick univ hs φ hr ok 0 fuel,dite_eq_left rfl]
    rfl
  | succ n ih =>
    by_cases done : S = univ
    · subst S
      rw [execute.eq_def ha correct h hx full pick univ hs φ hr ok (n+1) fuel,dite_eq_left rfl,Process.execute,ite_eq_left rfl]
      rfl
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
    have size : Fintype.card V ≤ n + p.next.card := by
      have := card_lt_card step
      omega
    let tail := execute ha correct h hx full pick p.next (hs.mono step.1) _
      ext.1 (mark x (φ W) W T ok) n size
    have agree : tail.F.φ W = φ W :=
      (tail.agree W (retained_mono Y step.1 ho.1)).trans (ext.2 W ho.1)
    have ready : Ready x Y p.prior tail.F.φ := by
      intro D hd
      have hh := (tail.agree D (retained_mono Y step.1 hd)).trans (ext.2 D hd)
      rw [hh]
      exact hr D hd
    have walk : raw S T (φ W) (ok W T) = z.walk := hp _ _ _ _ _ _ _ _ _
    rw [execute.eq_def ha correct h hx full pick S hs φ hr ok (n+1) fuel,dite_eq_right done,Process.execute,ite_eq_right done]
    refine (Process.records_prepend (p := p) hs ho tail.F ready).trans ?_
    rw [eq]
    simp only [walk]
    have hh := ih p.next (hs.mono step.1) _ ext.1 (mark x (φ W) W T ok) size
    exact congrArg₂ List.cons (congrArg (fun q => (⟨S,T,W,q,z.walk⟩ : Process.Record V)) agree) hh

theorem run_eq (ha : Active A Y) (correct : Optimize.Correct solver)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (full : ∀ i, i ∈ L)
    (hp : Projects pick raw) (hs : S.Nonempty) :
    records (run ha correct h hx full pick hs).F = Process.run solver L x A raw S :=
  trace ha correct h hx full hp S hs _ (SplitLP.ready correct hx h S)
    (fun _ _ => true) (Fintype.card V) (Nat.le_add_right _ _)

end ATSP.Runtime.Return.Schedule
