/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PlanCircuit
public import ATSP.Runtime.GateTimeFees
public import ATSP.Runtime.FiniteTour
public import ATSP.Runtime.AssignmentTime

/-! # From the circuit and pricing algorithms to complete tour computations -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 950000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.PlanTime
open ATSP.Machine Pricing Reach Local GateTape Prices.Compact BoxLP
open Process.Journal (output pick_time PickerTime)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {S : ∀ u, Finset (Fin (n u))} {r : ∀ u, Fin (n u)}
    {c : ∀ u, DirectedMetric (Fin (n u))}
    {t : ∀ u, Retain.Plan (Pivot.generate (solver standard)) standard (r u) (List.finRange (n u))
      (fun i => List.mem_finRange i) (c u) (S u)}

theorem Prepared.fees (a : Prepared e t) (ht : ∀ u, (t u).Good) :
    FeesTime e (fun u => (t u).fees) :=
  GateTape.fees_time (t := t) ht a.graph a.prices a.root (EulerPaths.fin_order a.hn)
    a.original a.corrected

theorem rooted_good {m : ℕ} (a : DirectedMetric (Fin m)) (v : Fin m) :
    (rooted a v).Good :=
  Retain.tourPlan_good standard v (fun i => List.mem_finRange i) a (Finset.singleton_nonempty v)

theorem seeded_good {m : ℕ} (a : DirectedMetric (Fin m)) (v i : Fin m) (l : List (Fin m)) :
    (seeded a v i l).Good :=
  Retain.fromInitial_good (Pivot.adequate (correct standard)) standard v (fun j => List.mem_finRange j)
    a (show (i :: l).toFinset.Nonempty from ⟨i,List.mem_toFinset.mpr List.mem_cons_self⟩)
    (initialTour standard a v).val (initialTour standard a v).property

theorem rooted_time (hn : Runs e n) (hc : Runs e (fun u => MetricTape.entries (c u)))
    (hr : Runs e (fun u => (r u).val)) :
    HasOrder e (fun u => numberedTour (c u) (r u)) := by
  have a := prepare_rooted (r := r) hn hc hr
  have z : HasOrder e (fun u => ([] : List (Fin (n u)))) := Runs.const []
  apply (seeded_time (v := r) circuit_time a (a.fees (fun u => rooted_good _ _)) hr z).congr
  intro u
  exact congrArg (List.map Fin.val) (rooted_eq (c u) (r u)).symm

theorem large_time (hn : Runs e n) (hc : Runs e (fun u => MetricTape.entries (c u)))
    (hr : Runs e (fun u => (r u).val)) :
    HasOrder e (fun u => largeTour standard (fun i => List.mem_finRange i) (c u) (r u)) := by
  let w := fun u => SeedSearch.enlarged (c u) (r u)
  have a := prepare_seeded (r := r) hn hc hr
  have z := SeedSearch.enlarged_time (r := r) hn hc hr
  have l : HasOrder e (fun u => (w u).2) := z.snd
  exact seeded_time (v := fun u => (w u).1) circuit_time a
    (a.fees (fun u => seeded_good _ _ _ _)) z.fst l

def tour : DP.Tours := fun _ c r => numberedTour c r
def finite : DP.Tours := fun _ c r => finiteTour c r

theorem tour_time : DP.TourTime tour := by
  rw [DP.tour_time_iff]
  have z := Runs.input (fun u : DP.TourCase => MetricTape.tourRecord u.2.2 u.2.1)
  exact rooted_time (r := fun u : DP.TourCase => u.2.1)
    (c := fun u => u.2.2) z.fst z.snd.fst z.snd.snd

theorem finite_time : DP.TourTime finite := by
  rw [DP.tour_time_iff]
  have z := Runs.input (fun u : DP.TourCase => MetricTape.tourRecord u.2.2 u.2.1)
  have a := large_time (r := fun u : DP.TourCase => u.2.1)
    (c := fun u => u.2.2) z.fst z.snd.fst z.snd.snd
  have b := (DP.tour_time_iff _).mp Halving.tour_time
  apply ((z.fst.ltN (.const 64)).branch b a).congr
  intro u
  dsimp only [finite,finiteTour,MetricTape.tourRecord]
  by_cases h : u.1 < 64 <;> simp only [h,ite_true,ite_false] <;> rfl

theorem tour_approx : DP.TourApprox 5.664071 tour := by
  apply DP.from_lp
  intro m c s
  rw [show (5.664071 : ℚ) = 5664071 / 1000000 by norm_num]
  exact numberedTour_spec c s

theorem binary_of_time {f : DP.Tours} (ht : DP.TourTime f) :
    MetricTape.Binary (fun x : DP.TourCase => MetricTape.tour x.2.2 x.2.1)
      (fun x => MetricTape.answer (f x.1 x.2.2 x.2.1)) :=
  MetricTape.tour_time (Ω := DP.TourCase) (n := fun x => x.1) (c := fun x => x.2.2)
    (s := fun x => x.2.1) (l := fun x => f x.1 x.2.2 x.2.1)
    ((DP.tour_time_iff _).mp ht)

end ATSP.Runtime.PlanTime
