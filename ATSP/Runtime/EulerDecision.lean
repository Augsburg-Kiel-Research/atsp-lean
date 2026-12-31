/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerRaw

/-!
# The binary special walk selector

For each adaptive call, validate the generated candidates, compute the
normalizing distances, test both port tables and search the certificate
formulas in their prescribed order. The reverse branch returns its physical
walk in the original orientation.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
namespace ATSP.Runtime.Decision
open ATSP.Machine Pricing Reach Prices.Compact Process.Journal Rank
variable {Ω : Type} {R : Type} [ATSP.Machine.Code R] {e : Ω → R} {n : Ω → ℕ}
    {L : ∀ u, List (Fin (n u))} {x φ : ∀ u, Amount (Fin (n u))}
    {B S T : ∀ u, Finset (Fin (n u))} {p : ∀ u, Point (Fin (n u))}
    {r : ∀ u, Fin (n u)} {F G : ∀ u, Source (Fin (n u))}

theorem choose_time (full : ∀ t i, i ∈ L t) (hr : Runs e (fun t => (r t).val))
    (hl : HasOrder e L) (hx : HasGraph e x) (hφ : HasGraph e φ)
    (hp : HasHeights e p) (hb : HasVertices e B) (hS : HasVertices e S)
    (ht : HasVertices e T) (hc : Scan e (fun t => F t (S t) (T t) (φ t)) (fun _ => describe)) :
    Runs e (fun t => (answer (choose (L t) (full t) (x t) (φ t) (p t) (B t) (S t)
      (T t) (F t))).getD ((r t).val,(r t).val,[])) :=
  (raw_time full hr hl hx hφ hp hb hS ht (candidates_time hx ht hc)).getD
    (hr.pair (hr.pair (.const [])))

def turn (w : PathCode) : PathCode := (w.2.1,w.1,(w.1 :: w.2.2).reverse.tail)

theorem turn_time {w : Ω → PathCode} (h : Runs e w) :
    Runs e (fun t => turn (w t)) :=
  h.snd.fst.pair (h.fst.pair (h.fst.cons h.snd.snd).reverse.tail)

private theorem turn_eq {m : ℕ} {x : Amount (Fin m)} {T : Finset (Fin m)}
    (z : Option (Trial x T)) (r : Fin m) :
    turn ((answer z).getD (r.val,r.val,[])) =
      describe ((z.map fun a => (a.H.stop.val,a.H.start.val,
        (a.H.start.val :: a.H.trail).reverse.tail)).getD (r,r,[])) := by
  cases z with
  | none => rfl
  | some a =>
    simp only [turn,answer,Option.map_some,Option.getD_some,candidateCode,walk,describe,
      List.map_tail,List.map_reverse,List.map_cons]

theorem picker_time (full : ∀ u i, i ∈ L u)
    (hr : Runs e (fun u => (r u).val))
    (ho : HasOrder e L) (hx : HasGraph e x) (hp : HasHeights e p) (hb : HasVertices e B)
    (hf : SourceTime e F) (hg : SourceTime e G) :
    PickerTime e (fun u => picker (r u) (L u) (full u) (x u) (p u) (B u) (F u) (G u)) := by
  intro Γ D inst z f U V q b hz hu hv hq _
  have g : HasGraph z (fun t => x (f t)) := hx.base hz
  have y := EulerPaths.transpose_time (EulerPaths.difference_time g hq)
  have a := choose_time (e := z) (r := fun t => r (f t)) (F := fun t => F (f t))
    (p := fun t => p (f t)) (B := fun t => B (f t)) (fun t => full (f t))
    (hr.base hz) (ho.base hz) g hq (hp.base hz) (hb.base hz) hu hv (hf f hz hu hv hq)
  have c := choose_time (e := z) (r := fun t => r (f t)) (F := fun t => G (f t))
    (p := fun t => p (f t)) (B := fun t => B (f t)) (fun t => full (f t))
    (hr.base hz) (ho.base hz) (EulerPaths.transpose_time g) y (hp.base hz) (hb.base hz)
    hu hv (hg f hz hu hv y)
  have h := needs_time (e := z) (r := fun t => r (f t)) (L := fun t => L (f t))
    (p := fun t => p (f t)) (B := fun t => B (f t))
    (hr.base hz) (ho.base hz) g hq hv ((hp.list hb).base hz)
  apply (h.test.branch a (turn_time c)).congr
  intro t
  dsimp only [picker]
  split
  · cases choose (L (f t)) (full (f t)) (x (f t)) (q t) (p (f t)) (B (f t)) (U t) (V t)
      (F (f t)) <;> rfl
  exact turn_eq _ _

end ATSP.Runtime.Decision
