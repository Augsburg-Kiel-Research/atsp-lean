/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGateSearch
public import ATSP.Runtime.OptionGateMenu
public import ATSP.Runtime.OptionGateCapacity

/-! # Subdivided graphs. The complete local search in polynomial time -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open GateTape (items Catalog product table read_table lookup both first)
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices)
open ATSP.Machine Local OfferLP BoxLP Gate

variable {Ω : Type*} {R A B : Type} [Code R] [Code B] [Inhabited B] {e : Ω → R}
    {n : Ω → ℕ} {S : ∀ u, Finset (V (n u))} {x φ : ∀ u, Amount (V (n u))}
    {Y : ∀ u, Prices.Shore (S u) → ℚ} {H : ∀ u, Deletion.Node (x u) (Y u)}
    {d : ∀ u, Data (V (n u))} {σ τ C : Ω → ℚ} {ord : List A}
    {modes : ∀ u, A → Mode (V (n u))}

theorem first_time {l : Ω → List (Bool × B)} (h : Runs e l) :
    Runs e (fun u => GateTape.first (l u)) :=
  ((h.keep (fun _ i => i.1) Runs.slot.fst).headD (.const (false,default))).snd

theorem quote_time_full (tag : A → B) (hz : ∀ u, Valid (H u) (d u)) (hs : ∀ u, 0 ≤ σ u)
    (has : ∀ u, ∃ i ∈ ord, ∃ p : Offer (H u) (φ u) (σ u) (τ u) (C u), (modes u i).Accepts p.p)
    (hx : HasGraph e x) (hφ : HasGraph e φ) (hd : Runs e (fun u => matrix (d u)))
    (hr : HasVertices e (fun u => (H u).zone))
    (hi : Runs e (fun u => vertex (n u) (H u).i)) (hj : Runs e (fun u => vertex (n u) (H u).j))
    (hσ : Runs e σ) (hτ : Runs e τ) (hc : Runs e C)
    (hm : ∀ i ∈ ord, Runs e (fun u => mode (modes u i))) :
    Runs e (fun u => chosen tag (Gate.quote (oracle (n u)) (hz u) (hs u) ord (modes u) (has u))) := by
  let z := fun u (i : A × Option Bool) => trial (capacity (x u) (φ u) (H u).zone)
    (τ u) (d u) (H u).i (H u).j (σ u) (C u) (modes u i.1) i.2
  have hc' := caps_time hx hφ hr
  have h : Runs e (fun u =>
      (ord.product tariffs).map (fun i => result (z u i) (tag i.1))) := by
    refine Runs.mapConst _ ?_
    intro i hi'
    have hm' := hm i.1 (List.mem_product.mp hi').1
    have ha := menu_time hd hi hj i.2
    have ht : Runs e (fun u => record (z u i)) :=
      hx.fst.pair (hc'.pair (ha.pair (hm'.pair
        (hτ.pair (hσ.pair (hc.pair (.const (decide (i.2 = some false)))))))))
    have hp := solve_time ht
    exact hp.fst.pair ((Runs.const (tag i.1)).pair (ha.pair hp.snd))
  exact (first_time h).congr fun u => trials_eq tag (hz u) (hs u) (has u)

end ATSP.Runtime.OptionGate
