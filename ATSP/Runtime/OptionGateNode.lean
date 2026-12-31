/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGateQuote
public import ATSP.Runtime.OptionGatePlan

/-! # Subdivided graphs. A single local optimization, with all scalar parameters exposed -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open GateTape (items Catalog product table read_table lookup both)
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices)
open ATSP.Machine Local OfferLP BoxLP Gate Deletion

variable {m : ℕ} {S : Finset (V m)} {a : Amount (V m)} {Y : Prices.Shore S → ℚ}

def node (H : Node a Y) (d : Data (V m)) (σ τ C : ℚ) :=
  ((m,OptionTape.vector a),matrix d,pack (vertex m) H.zone,vertex m H.i,vertex m H.j,σ,τ,C)

variable {Ω : Type*} {R A B : Type} [Code R] [Code B] [Inhabited B] {e : Ω → R}
    {n : Ω → ℕ} {T : ∀ u, Finset (V (n u))} {x φ : ∀ u, Amount (V (n u))}
    {y : ∀ u, Prices.Shore (T u) → ℚ} {H : ∀ u, Node (x u) (y u)}
    {d : ∀ u, Data (V (n u))} {σ τ C : Ω → ℚ} {ord : List A}
    {modes : ∀ u, A → Mode (V (n u))}

theorem node_quote (tag : A → B) (hz : ∀ u, Valid (H u) (d u)) (hs : ∀ u, 0 ≤ σ u)
    (has : ∀ u, ∃ i ∈ ord, ∃ p : Offer (H u) (φ u) (σ u) (τ u) (C u), (modes u i).Accepts p.p)
    (hn : Runs e (fun u => node (H u) (d u) (σ u) (τ u) (C u))) (hφ : HasGraph e φ)
    (hm : ∀ i ∈ ord, Runs e (fun u => mode (modes u i))) :
    Runs e (fun u => chosen tag (Gate.quote (oracle (n u)) (hz u) (hs u) ord (modes u) (has u))) :=
  quote_time_full tag hz hs has hn.fst hφ hn.snd.fst hn.snd.snd.fst hn.snd.snd.snd.fst
    hn.snd.snd.snd.snd.fst hn.snd.snd.snd.snd.snd.fst hn.snd.snd.snd.snd.snd.snd.fst
    hn.snd.snd.snd.snd.snd.snd.snd hm

theorem boundary_time (hx : HasGraph e x) (hS : HasVertices e T) :
    Runs e (fun u => incoming (x u) (T u)) ∧ Runs e (fun u => outgoing (x u) (T u)) := by
  let l := fun u => ordered (vertex (n u)) (T u)
  let t := fun u => (Finset.univ \ T u)
  let a := fun u => vertex (n u)
  let z := setRead T e a
  let r := fun v : Cursor l => ordered (vertex (n v.w)) (t v.w)
  have he : HasVertices z (fun v => t v.w) := ((vertices hx.fst).diff hS).capture
  have hs : Runs z (fun v => vertex (n v.w) v.item) := HasSet.item
  have h : HasGraph z (fun v => x v.w) := hx.capture
  have h' : HasGraph (setRead (fun v : Cursor l => t v.w) z (fun v => vertex (n v.w)))
      (fun u => x u.w.w) := h.capture
  constructor
  · exact hS.sum _ (he.sum _ (flow_time (Ω := Cursor r) (i := fun v => v.item)
      (j := fun v => v.w.item) h' HasSet.item hs.capture))
  · exact hS.sum _ (he.sum _ (flow_time (Ω := Cursor r) (j := fun v => v.item)
      (i := fun v => v.w.item) h' hs.capture HasSet.item))

end ATSP.Runtime.OptionGate
