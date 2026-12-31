/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.LabelCosts

/-! # Product returns and the four port distributions in Table 2 -/

@[expose] public section
namespace ATSP.Local.GenericDecision
open Finset Prices Rank Scale.Ports ATSP.Certificate.Tour ATSP.Certificate.Tour.Table

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} (a : GenericDecision x φ Y S T)

def named : Table.Port → Local.Port V → ℚ
  | .u => a.hPorts
  | .t => a.tPorts
  | .z => embed true false (a.m.model.zLaw a.y₀)
  | .w => embed false false (a.m.model.wLaw a.x₀)

def names := a.m.model.names a.x₀ a.y₀

theorem named_eq (p : Table.Port) (f : T → ℚ) :
    avg (a.named p) (fun q => f (site a.H.start q.2.2.2)) =
      avg a.names.μ (fun w => f (a.names.draw p.atVertex w)) := by
  refine Eq.trans ?_ (a.m.model.port_average a.x₀ a.y₀ f p).symm
  cases p
  · exact location_avg true true _ _ _ (a.lower_placed true) f
  · exact location_avg false true _ _ _ (a.lower_placed false) f
  · exact (location_avg true false _ _ a.m.R.loc (a.upper_placed true
      (a.m.model.input a.y₀).top.toSelection) f).trans (a.m.R.high_eq f _)
  · exact (location_avg false false _ _ a.m.W.loc (a.upper_placed false
      (a.m.model.output a.x₀).top.toSelection) f).trans (a.m.W.high_eq f _)

theorem product_eq (p q : Table.Port) :
    independentSaving a.metric.D (a.named p) (a.named q) =
      a.names.productSaving p.atVertex q.atVertex := by
  let f (v w : T) := 1 - a.m.G.length v w
  refine Eq.trans (a.named_eq p (fun v => avg (a.named q) (fun r =>
    f v (site a.H.start r.2.2.2)))) ?_
  exact sum_congr rfl fun w _ =>
    congrArg (a.names.μ w * ·) (a.named_eq q (f (a.names.draw p.atVertex w)))

theorem D1_eq : independentSaving a.metric.D a.hPorts a.tPorts = D1.eval a.point := by
  refine (a.product_eq .u .t).trans ?_
  change a.names.productSaving Table.Port.u.atVertex t = (t.into .u).eval (a.names.point 0 0)
  rw [into_eq,Names.point_profile]
  exact (a.m.model.distances a.x₀ a.y₀).in_eq _ _

theorem D2_eq : independentSaving a.metric.D a.tPorts a.hPorts = D2.eval a.point := by
  refine (a.product_eq .t .u).trans ?_
  change a.names.productSaving Table.Port.t.atVertex u = (u.into .t).eval (a.names.point 0 0)
  rw [into_eq,Names.point_profile]
  exact (a.m.model.distances a.x₀ a.y₀).in_eq _ _

theorem Vz_eq : independentSaving a.metric.D a.tPorts (a.named .z) = Vz.eval a.point := by
  refine (a.product_eq .t .z).trans ?_
  change a.names.productSaving t Table.Port.z.atVertex = (t.outOf .z).eval (a.names.point 0 0)
  rw [outOf_eq,Names.point_profile]
  exact (a.m.model.distances a.x₀ a.y₀).out_eq _ _

theorem Vw_eq : independentSaving a.metric.D (a.named .w) a.hPorts = Vw.eval a.point := by
  refine (a.product_eq .w .u).trans ?_
  change a.names.productSaving Table.Port.w.atVertex u = (u.into .w).eval (a.names.point 0 0)
  rw [into_eq,Names.point_profile]
  exact (a.m.model.distances a.x₀ a.y₀).in_eq _ _

theorem tb_le {z : Local.Port V → ℚ} (hz : Probability z) :
    t.b.eval a.point ≤ independentSaving a.metric.D a.tPorts z := by
  have eq := a.named_eq .t (fun v => 1-a.m.G.outMax v)
  change avg a.tPorts _ = (a.names.expected t).b at eq
  change (profile (a.names.point 0 0) t).b ≤ _
  rw [Names.point_profile,← eq]
  apply avg_mono (embed_law _ _ a.m.W.lower_law)
  intro p
  rw [← avg_const hz (1-a.m.G.outMax _)]
  exact avg_mono hz (fun _ => sub_le_sub le_rfl (a.m.G.outgoing _ _))

theorem ua_le {z : Local.Port V → ℚ} (hz : Probability z) :
    u.a.eval a.point ≤ independentSaving a.metric.D z a.hPorts := by
  have eq := a.named_eq .u (fun v => 1-a.m.G.inMax v)
  change avg a.hPorts _ = (a.names.expected u).a at eq
  change (profile (a.names.point 0 0) u).a ≤ _
  rw [Names.point_profile,← eq,independentSaving,← avg_const hz (avg a.hPorts _)]
  apply avg_mono hz
  intro p
  exact avg_mono (embed_law _ _ a.m.R.lower_law) (fun _ => sub_le_sub le_rfl (a.m.G.incoming _ _))

end ATSP.Local.GenericDecision
