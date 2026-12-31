/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeProfile

/-! # Exact comparison of scaled return plans -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Prices Prices.Compact Finset

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))}
    {p : ∀ u, Point (Fin (n u))} {D : ∀ u, Finset (Fin (n u))}
    {feas : ∀ u, PathFeasible (s u) (t u) (x u)} {P Q : ∀ u, ReturnPlan (feas u) (D u)}

theorem Ready.choose {b : Ω → Prop} [DecidablePred b]
    (hp : Ready e P) (hq : Ready e Q) (hb : Runs e (fun u => decide (b u))) :
    Ready e (fun u => if b u then P u else Q u) := by
  refine ⟨⟨?_⟩,⟨?_⟩⟩
  · intro Γ S _ g r i hg hi
    apply ((hb.base (p := r) hg).branch (hp.middle.run r i hg hi)
      (hq.middle.run r i hg hi)).congr
    intro y
    split <;> rfl
  · intro Γ S _ g r i hg hi
    apply ((hb.base (p := r) hg).branch (hp.portion.run r i hg hi)
      (hq.portion.run r i hg hi)).congr
    intro y
    split <;> rfl

namespace Core
variable (z : Core e x p s t) (rep : ∀ u, Representatives (x u) (D u))
    (hn : ∀ u A, 0 ≤ prices (p u) {s u,t u} A) (hd : HasVertices e D) {j : ∀ u, D u}
include z hd

theorem arm (hp : Ready e P) (hj : Runs e (fun u => (j u).val.val)) :
    Runs e (fun u => Return.arm (orderOf rep feas u) (metricOf x hn u)
      (List.finRange (n u)) (P u) (j u)) := by
  let k := fun u => succOf rep feas u (j u)
  let a := fun u => ((P u).middle (j u)).start
  let b := fun u => ((P u).middle (k u)).stop
  let c := fun u (i : Exits (feas u) (j u).val) => ((orderOf rep feas u).pair (j u) i).val.1
  let f := fun u (i : Exits (feas u) (j u).val) =>
    (P u).y (j u) i * ((metricOf x hn u (j u).val).cost i.val.1 (a u) +
      (metricOf x hn u (k u).val).cost (b u) (c u i))
  have hk := next_time z.graph hd z.start z.stop hj rep feas
  have ha := (hp.middle.get (i := j) hj).fst
  have hb := (hp.middle.get (i := k) hk).snd.fst
  refine sum_time (a := exitOf feas (fun u => (j u).val)) (q := f)
    (exits_time feas z.graph hj z.stop) (fun _ => (port_inj _).comp Subtype.val_injective) ?_
  constructor
  intro Γ S _ g r i hg hi
  have zz := z.base r hg
  have hh := pair_time (r := fun y => j (r y)) (a := i) (feas := fun y => feas (r y))
    zz.graph (hd.base (p := r) hg) zz.start zz.stop (hj.base (p := r) hg) hi
    (fun y => rep (r y))
  have hy := hp.portion.run r (fun y => ⟨j (r y),i y⟩) hg ((hj.base (p := r) hg).pair hi)
  have h₁ := (z.cost hn hj).run r (fun y => ((i y).val.1,a (r y))) hg
    (hi.fst.pair (ha.base (p := r) hg))
  have h₂ := (z.cost hn hk).run r (fun y => (b (r y),c (r y) (i y))) hg
    ((hb.base (p := r) hg).pair hh.fst)
  exact hy.mul (h₁.add h₂)

theorem saving (hp : Ready e P) :
    Runs e (fun u => Return.saving (orderOf rep feas u) (metricOf x hn u)
      (List.finRange (n u)) (p u) 2.807 (P u)) := by
  let f := fun u (j : D u) =>
    let m := (P u).middle j
    (2.807 + 1) * Return.covered (p u) {s u,t u} m.start.val m.path -
      Network.charge (Sparse.edge (p u) {s u,t u}) m.start.val m.path -
      Return.arm (orderOf rep feas u) (metricOf x hn u) (List.finRange (n u)) (P u) j
  have h : Query e (indexOf D) f := by
    constructor
    intro Γ S _ g r i hg hi
    have zz := z.base r hg
    have hm := hp.middle.run r i hg hi
    let m := fun y => (P (r y)).middle (i y)
    have hc := covered_time (p := fun y => p (r y)) (B := fun y => {s (r y),t (r y)})
      (v := fun y => (m y).start.val) (l := fun y => (m y).path) zz.book hm.fst hm.snd.snd
    have toll := EulerPaths.charge_time (EulerPaths.toll_grid_time zz.graph.fst zz.book)
      hm.fst hm.snd.snd
    have ht := toll.congr (f' := fun y => Network.charge (Sparse.edge (p (r y)) {s (r y),t (r y)})
      (m y).start.val (m y).path) (fun y => EulerPaths.fee_map (f := vertex (n (r y)))
        (EulerPaths.grid_toll _ _) _ _)
    have ha := zz.arm (fun y => rep (r y)) (fun y => hn (r y))
      (hd.base (p := r) hg) (hp.base r hg) hi
    exact (((Runs.const (2.807+1)).mul hc).sub ht).sub ha
  have r := sum_time (members_time z.graph.fst hd)
    (fun _ _ _ h => Subtype.ext (Fin.ext h)) h
  apply r.congr
  intro u
  have eq : (Return.members (List.finRange (n u)) (D u)).toFinset = univ :=
    Return.set_eq (Return.members_full (finOrder _).full _)
  rw [eq]
  rfl

theorem prefer (hp : Ready e P) (hq : Ready e Q) :
    Ready e (fun u => Return.prefer (orderOf rep feas u) (metricOf x hn u)
      (List.finRange (n u)) (p u) 2.807 (P u) (Q u)) :=
  hq.choose hp ((z.saving rep hn hd hp).le (z.saving rep hn hd hq))

theorem scaled (feas : ∀ u, PathFeasible (s u) (t u) (x u))
    {c : ∀ u, DirectedMetric (Fin (n u))}
    (H : ∀ u, System (terminals (s u) (t u)) (arcCost (c u)) (x u)
      (prices (p u) {s u,t u}) (p u).π) :
    Ready e (fun u => Return.scaled (orderOf rep feas u) (metricOf x (fun y => (H y).nonneg) u)
      (routing H u) (finOrder (n u)).full) :=
  z.prefer rep (fun u => (H u).nonneg) hd (z.longest feas H D)
    (z.prefer rep (fun u => (H u).nonneg) hd (z.backward rep feas H hd) (z.forward rep feas H hd))

end Core
end ATSP.Runtime.ReturnTime
