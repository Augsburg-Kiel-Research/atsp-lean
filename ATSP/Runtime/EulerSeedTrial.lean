/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerSeedScore

/-! # Exact acceptance of a two- or three-piece seed -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
@[expose] public section
namespace ATSP.Runtime.SeedSearch
open ATSP.Machine Pricing Reach Prices.Compact SeedRoutes Network ATSP.Path

private theorem closed_iff {n : ℕ} (x : Amount (Fin n)) (w : Walk (Fin n)) :
    (Decision.certify x Finset.univ (w.1,w.1,w.2)).isSome = true ↔ SupportWalk x w.1 w.1 w.2 := by
  unfold Decision.certify
  split
  · next h => exact iff_of_true rfl h.walk
  · next h =>
      exact iff_of_false (by simp)
        (fun h₀ => h ⟨h₀,fun i _ => Finset.mem_univ i⟩)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {B : ∀ t, Finset (Fin (n t))} {p : ∀ t, Point (Fin (n t))}
    {c : ∀ t, DirectedMetric (Fin (n t))} {x : ∀ t, Amount (Fin (n t))}
    {a b d : ∀ t, Walk (Fin (n t))}

theorem matches_time (ha : Runs e (fun t => routeCode (a t)))
    (hb : Runs e (fun t => routeCode (b t))) :
    Runs e (fun t => decide (finish (a t).1 (a t).2 = (b t).1)) := by
  have vs : HasOrder e (fun t => (a t).1 :: (a t).2) := ha.fst.cons ha.snd
  have last := (Runs.reverse vs).atIndex (.const 0)
  apply (last.equal (hb.fst.call (Turing.MultiTapeTM.ComputableInPolyTime.optionSome code))).congr
  intro t
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,← List.head?_eq_getElem?,List.head?_reverse,List.getLast?_map,
    finish_last,Option.map_some,Option.some.injEq]
  exact ⟨Fin.ext,congrArg Fin.val⟩

theorem join_time (ha : Runs e (fun t => routeCode (a t)))
    (hb : Runs e (fun t => routeCode (b t))) (hd : Runs e (fun t => routeCode (d t))) :
    Runs e (fun t => routeCode (join (a t) (b t) (d t))) :=
  (ha.fst.pair ((ha.snd.append hb.snd).append hd.snd)).congr fun t => by
    simp only [routeCode,join,List.map_append]

theorem trial_time (hx : HasGraph e x) (hp : HasHeights e p) (hB : HasVertices e B)
    (hc : Runs e (fun t => MetricTape.entries (c t))) (ha : Runs e (fun t => routeCode (a t)))
    (hb : Runs e (fun t => routeCode (b t))) (hd : Runs e (fun t => routeCode (d t))) :
    Runs e (fun t => (trial (x t) (p t) (B t) (c t) (a t) (b t) (d t)).map routeCode) := by
  let w := fun t => join (a t) (b t) (d t)
  have hw : Runs e (fun t => routeCode (w t)) := join_time (a := a) (b := b) (d := d) ha hb hd
  have ab := matches_time (a := a) (b := b) ha hb
  have bd := matches_time (a := b) (b := d) hb hd
  have da := matches_time (a := d) (b := a) hd ha
  have walk := Decision.certify_time (w := fun t => ((w t).1,(w t).1,(w t).2))
    hx (Pricing.vertices hx.fst) (hw.fst.pair (hw.fst.pair hw.snd))
  have size := hw.snd.count.leN ((Runs.const 3).times hx.fst)
  have score := saving_time (w := w) hp hB hc hw
  have gate := ab.conj (bd.conj (da.conj (walk.test.conj (size.conj score))))
  apply (gate.branch (hw.call (Turing.MultiTapeTM.ComputableInPolyTime.optionSome code))
    (.const none)).congr
  intro t
  dsimp only [trial,w]
  rw [apply_ite (Option.map routeCode)]
  let := check (x t) (w t).1 (w t).1 (w t).2
  refine if_congr ?_ rfl rfl
  simp only [closed_iff,routeCode,List.length_map,Fintype.card_fin]

end ATSP.Runtime.SeedSearch
