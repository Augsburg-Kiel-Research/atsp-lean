/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeAdjusted
public import ATSP.Runtime.GateTimeClear

/-! # Binary evaluation of a retained tariff in either orientation -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime
open ATSP.Machine Pricing Reach Prices.Compact Rank

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x φ : ∀ t, Amount (Fin (n t))} {B S T : ∀ t, Finset (Fin (n t))}
    {p : ∀ t, Point (Fin (n t))} {r i : ∀ t, Fin (n t)}
    {L K l : ∀ t, List (Fin (n t))} {Q : Ω → Finset ℚ}
    {F G : ∀ t, Decision.Source (Fin (n t))} {b active : Ω → Bool} {d y : Ω → ℚ}

theorem Decision.raw_rates_time (full : ∀ t i, i ∈ K t) (hr : Runs e (fun t => (r t).val))
    (hk : HasOrder e K) (hx : HasGraph e x) (hφ : HasGraph e φ)
    (hp : HasHeights e p) (hb : HasVertices e B) (hs : HasVertices e S) (ht : HasVertices e T)
    (hc : Scan e (fun t => F t (S t) (T t) (φ t)) (fun _ => Process.Journal.describe))
    (hq : HasSet e (fun _ => number) Q) (o : Bool) :
    Runs e (fun t => rawRates (r t) (K t) (full t) (x t) (φ t) (p t) (B t)
      (S t) (T t) (F t) (Q t) o) := by
  let q := fun t => (Paths.farthest (K t) (x t) (T t)
    (Sparse.edge (p t) (B t))).getD (r t,r t)
  exact rates_pair_time (q := q) full hk hx hφ hp hb hs ht
    (EulerPaths.chosen_pair (p := p) (B := B) (s := r) hk hx ht (hp.list hb) hr)
    (candidates_time hx ht hc) hq o

theorem Retain.replay_time (full : ∀ t i, i ∈ K t) (hr : Runs e (fun t => (r t).val))
    (ho : HasOrder e L) (hk : HasOrder e K) (hx : HasGraph e x) (hφ : HasGraph e φ)
    (hp : HasHeights e p) (hb : HasVertices e B) (hs : HasVertices e S) (ht : HasVertices e T)
    (hf : Scan e (fun t => F t (S t) (T t) (φ t)) (fun _ => Process.Journal.describe))
    (hg : Scan e (fun t => G t (S t) (T t) (rev (x t - φ t))) (fun _ => Process.Journal.describe))
    (hflag : Runs e b) (hi : Runs e (fun t => (i t).val)) (hl : HasOrder e l)
    (hq : HasSet e (fun _ => number) Q) (o : Bool)
    (hd : Runs e d) (hy : Runs e y) (ha : Runs e active) :
    Runs e (fun t => replay (r t) (L t) (K t) (full t) (x t) (φ t) (p t) (B t) (S t) (T t)
      (F t) (G t) (b t) (i t) (l t) (Q t) o (d t) (y t) (active t)) := by
  have yes := Process.Journal.call_time (p := p) (B := B) hr ho hx hφ ht (hp.list hb) hflag
  have needs := Process.Journal.needs_time (p := p) (B := B) hr hk hx hφ ht (hp.list hb)
  have f := Decision.raw_rates_time (F := F) full hr hk hx hφ hp hb hs ht hf hq o
  have g := Decision.raw_rates_time (F := G) full hr hk (EulerPaths.transpose_time hx)
    (EulerPaths.transpose_time (EulerPaths.difference_time hx hφ)) hp hb hs ht hg hq (!o)
  have hw := GateTape.charge_time (p := p) (B := B) (s := i) (L := l) hx.fst (hp.list hb) hi hl
  have hD := EulerPaths.level_time (p := p) (B := B) (s := r) ho hx ht (hp.list hb) hr
  exact yes.test.branch (needs.test.branch (f.getD (.const (0,0))) (g.getD (.const (0,0))))
    (GateTape.usual_time hw hD hd hy hq ha)

end ATSP.Runtime
