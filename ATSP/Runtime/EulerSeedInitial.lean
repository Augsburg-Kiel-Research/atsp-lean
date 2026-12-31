/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerSeedSearch
public import ATSP.Runtime.PriceMachine
public import ATSP.Runtime.LargeTour

/-! # From a single binary metric and root to the enlarged tour seed -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.SeedSearch
open ATSP.Machine Pricing Reach SeedRoutes BoxLP Turing.MultiTapeTM

section
variable {n : ℕ} (c : DirectedMetric (Fin n)) (r : Fin n)

def pricing : Case :=
  ⟨n,c,r,r,(initialTour standard c r).val,by
    have hz : Prices.terminals r r = 0 := by funext i; simp [Prices.terminals]
    rw [hz,Finset.pair_eq_singleton]
    exact (initialTour standard c r).property⟩

def enlarged : Walk (Fin n) :=
  let a := (initialTour standard c r).val
  let L := SeedRoutes.routes a.1 a.2 {r} (List.finRange n)
  select a.1 a.2 {r} c L r

theorem enlarged_spec (h : 14 ≤ n) :
    let a := (initialTour standard c r).val
    Good a.1 a.2 {r} c (enlarged c r) := by
  let a := initialTour standard c r
  obtain ⟨z,hz,hv,hx,_⟩ := Initial.tour standard c r
  have eq : z = a.val := Option.some.inj (hz.symm.trans a.property)
  subst z
  exact select_spec r hx hv.sys (by simpa using h)
    (SeedRoutes.paths (L := List.finRange n) (by simp) hx hv.sys)
end

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {c : ∀ t, DirectedMetric (Fin (n t))} {r : ∀ t, Fin (n t)}

theorem pricing_time (hn : Runs e n) (hc : Runs e (fun t => MetricTape.entries (c t)))
    (hr : Runs e (fun t => (r t).val)) :
    Runs e (fun t => tables (initialTour standard (c t) (r t)).val) :=
  tables_time.base (p := fun t => pricing (c t) (r t)) ((hn.pair (hr.pair hr)).pair hc)

theorem enlarged_time (hn : Runs e n) (hc : Runs e (fun t => MetricTape.entries (c t)))
    (hr : Runs e (fun t => (r t).val)) :
    Runs e (fun t => routeCode (enlarged (c t) (r t))) := by
  have a := pricing_time (r := r) hn hc hr
  exact ordered_time (x := fun t => (initialTour standard (c t) (r t)).val.1)
    (p := fun t => (initialTour standard (c t) (r t)).val.2) (r := r)
    (EulerPaths.fin_order hn) (hn.pair a.fst) (HasHeights.of_columns hn a.snd) hc hr

theorem binary_seed :
    MetricTape.Binary (fun t => MetricTape.tour (c t) (r t))
      (fun t => code (routeCode (enlarged (c t) (r t)))) := by
  let z : Ω → (m : ℕ) × Fin m × DirectedMetric (Fin m) := fun t => ⟨n t,r t,c t⟩
  have h := Runs.input (fun t => MetricTape.tourRecord (c t) (r t))
  exact MetricTape.binary_of_runs (z := z) (g := fun t => routeCode (enlarged (c t) (r t)))
    MetricTape.tourRecord_time (enlarged_time (r := r) h.fst h.snd.fst h.snd.snd)
    (ComputableInPolyTime.id' (encIn := code))

end ATSP.Runtime.SeedSearch
