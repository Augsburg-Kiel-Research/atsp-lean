/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGateSolver
public import ATSP.Runtime.GateTimeSearch

/-! # Subdivided graphs. Exact first-success search over the local offer modes

Trials are enumerated in the same order as the functional algorithm.
The selected record includes the branch tag, all tariff fields and
the accepted plan, with no supplied feasibility bit. -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open GateTape (items Catalog product table read_table lookup both)
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices)
open ATSP.Machine Local OfferLP BoxLP Gate

variable {A B C : Type}

open GateTape (first first_eq)

def oracle (m : ℕ) : Oracle (V m) :=
  ⟨solve standard,accepts standard,present standard⟩

variable {m : ℕ} {S : Finset (V m)} {x : Amount (V m)} {Y : Prices.Shore S → ℚ}
    {H : Deletion.Node x Y} {d : Data (V m)} {σ τ C₀ : ℚ}
    {φ : Amount (V m)} {ord : List A} {modes : A → Mode (V m)}

def trial (cap : Port (V m) → ℚ) (τ : ℚ) (d : Data (V m)) (s t : V m)
    (σ C₀ : ℚ) (r : Mode (V m)) (k : Option Bool) : Input (V m) :=
  ⟨cap,τ,menu d s t k,σ,C₀,r,decide (k = some false)⟩

def result (z : Input (V m)) (tag : B) :=
  ((output z).1,tag,rates z.a,(output z).2)

def chosen (tag : A → B) (q : Quote H φ σ τ C₀ modes) :=
  (tag q.i,rates q.a,plan q.p)

theorem result_ok (z : Input (V m)) (tag : B) :
    (result z tag).1 = ((oracle m).solve z).isSome := by
  dsimp only [result,oracle]
  rw [output]
  cases solve standard z <;> rfl

theorem result_value (z : Input (V m)) (tag : B) (p : Plan z.cap z.τ)
    (h : (oracle m).solve z = some p) :
    (result z tag).2 = (tag,rates z.a,plan p) := by
  dsimp only [oracle] at h
  rw [result,output,h]

theorem trials_lemma (o : Oracle (V m))
    (out : Input (V m) → B → Bool × B × GateTape.Rates × List ℚ)
    (test : ∀ z b, (out z b).1 = (o.solve z).isSome)
    (read : ∀ z b p, o.solve z = some p → (out z b).2 = (b,rates z.a,plan p))
    [Inhabited B] (tag : A → B) (hz : Valid H d) (hs : 0 ≤ σ)
    (has : ∃ i ∈ ord, ∃ u : Offer H φ σ τ C₀, (modes i).Accepts u.p) :
    GateTape.first ((ord.product tariffs).map (fun i =>
      out (trial (capacity x φ H.zone) τ d H.i H.j σ C₀ (modes i.1) i.2) (tag i.1))) =
    chosen tag (Gate.quote o hz hs ord modes has) := by
  let z := fun i : A × Option Bool =>
    trial (capacity x φ H.zone) τ d H.i H.j σ C₀ (modes i.1) i.2
  let run (i : A × Option Bool) : Option (Plan (capacity x φ H.zone) τ) := o.solve (z i)
  have found : ∃ i ∈ ord.product tariffs, (run i).isSome = true := by
    obtain ⟨i,hi,u,hu⟩ := has
    obtain ⟨k,off,le⟩ := hz.cheaper hs u
    exact ⟨(i,k),List.mem_product.mpr ⟨hi,Gate.present _⟩,
      o.complete (z (i,k)) u.p ⟨le,hu,fun h => off (of_decide_eq_true h)⟩⟩
  exact first_eq run (fun i p => (tag i.1,rates (z i).a,plan p))
    (fun i => out (z i) (tag i.1)) (fun i => test (z i) (tag i.1)) (fun i p h => read (z i) (tag i.1) p h) _ found

theorem trials_eq [Inhabited B] (tag : A → B) (hz : Valid H d) (hs : 0 ≤ σ)
    (has : ∃ i ∈ ord, ∃ u : Offer H φ σ τ C₀, (modes i).Accepts u.p) :
    GateTape.first ((ord.product tariffs).map (fun i =>
      result (trial (capacity x φ H.zone) τ d H.i H.j σ C₀ (modes i.1) i.2) (tag i.1))) =
    chosen tag (Gate.quote (oracle m) hz hs ord modes has) := by
  exact trials_lemma (oracle m) result result_ok result_value tag hz hs has

end ATSP.Runtime.OptionGate
