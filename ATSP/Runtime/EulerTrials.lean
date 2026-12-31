/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerProfile
public import ATSP.Runtime.EulerValue
public import ATSP.Runtime.EulerGeometry
public import ATSP.Runtime.EulerPorts

/-! # Enumerating and testing the ordered list of gate trials -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Decision
open ATSP.Machine Pricing Reach Prices.Compact ATSP.Certificate.Tour Process.Journal
open scoped Classical

abbrev Choice := Table.ArmChoice × Table.Code
def options := arms.product codes
def tag (c : Choice) := options.idxOf c
abbrev TrialCode := PathCode × ℕ × ℕ × ℕ

def trialCode {m : ℕ} {x : Amount (Fin m)} {T : Finset (Fin m)}
    (v : Trial x T) : TrialCode :=
  (candidateCode v.H,v.x₀.val.val,v.y₀.val.val,tag (v.r,v.k))

variable {Ω : Type} {R : Type} [ATSP.Machine.Code R] {e : Ω → R} {n : Ω → ℕ}
    {x : ∀ t, Amount (Fin (n t))} {B S T : ∀ t, Finset (Fin (n t))}
    {p : ∀ t, Point (Fin (n t))}
    {vs : ∀ t, List (T t)} {C : ∀ t, List (Local.Candidate (x t) (T t))}
    {w : ∀ t, Trial (x t) (T t)}

theorem choice_time {k : Ω → Choice} (hk : Runs e (fun t => tag (k t)))
    (f : Ω → Choice → ℚ) (hf : ∀ i, Runs e (fun t => f t i)) :
    Runs e (fun t => f t (k t)) := by
  have a : Runs e (fun t => options.map (f t)) := Runs.mapConst options (fun i _ => hf i)
  apply ((a.atIndex hk).getD (.const 0)).congr
  intro t
  have h : k t ∈ options := List.mem_product.mpr ⟨arms_full _,codes_full _⟩
  have le : tag (k t) < options.length := List.idxOf_lt_length_iff.mpr h
  rw [List.getElem?_map,List.getElem?_eq_getElem le]
  simp [tag]

theorem trials_time (hc : Scan e C (fun _ => candidateCode))
    (hv : Scan e vs (fun t => regionKey (T t))) :
    Scan e (fun t => trials (C t) (vs t)) (fun _ => trialCode) := by
  have h : Scan e (fun _ => options) (fun _ => tag) := .const _
  apply (hc.product (hv.product (hv.product h))).congr
  intro t
  simp only [trials,List.map_map]
  rfl

variable {s : Scales.Row} {d y : Ω → ℚ}
    {L W : ∀ t, Table.Labels (Fin (n t) × Fin (n t)) (T t) s}
    {G : ∀ t, Table.Geometry (T t)}

theorem trial_entry (hs : Table.Bounds s)
    (hL : HasLabels e (fun t => arcKey (n t)) (fun t => regionKey (T t)) L)
    (hW : HasLabels e (fun t => arcKey (n t)) (fun t => regionKey (T t)) W)
    (hG : HasGeometry e (fun t => regionKey (T t)) G) (hy : Runs e y)
    (hw : Runs e (fun t => trialCode (w t))) :
    Runs e (fun t => entry (model hs (L t) (W t) (G t)) (y t) (w t).H.start (w t).H.stop
      (w t).x₀ (w t).y₀ (w t).r (w t).k) := by
  refine choice_time (k := fun t => ((w t).r,(w t).k)) hw.snd.snd.snd
    (fun t k => entry (model hs (L t) (W t) (G t)) (y t) (w t).H.start (w t).H.stop
      (w t).x₀ (w t).y₀ k.1 k.2) ?_
  intro k
  exact entry_time (i := fun t => (w t).H.start) (j := fun t => (w t).H.stop)
    (x := fun t => (w t).x₀) (y := fun t => (w t).y₀)
    hs hL hW hG hw.snd.fst hw.snd.snd.fst hw.fst.fst hw.fst.snd.fst hy k.1 k.2

def accepts {m : ℕ} {x : Amount (Fin m)} {T : Finset (Fin m)}
    (hs : Table.Bounds s) (L W : Table.Labels (Fin m × Fin m) T s)
    (G : Table.Geometry T) (p : Point (Fin m)) (B S : Finset (Fin m)) (d y : ℚ)
    (w : Trial x T) :=
  decide (2+y+1/100000000 - entry (model hs L W G) y w.H.start w.H.stop w.x₀ w.y₀ w.r w.k ≤
    value (active p B) (prices p B) S d w.H)

theorem accepts_time (hs : Table.Bounds s)
    (hL : HasLabels e (fun t => arcKey (n t)) (fun t => regionKey (T t)) L)
    (hW : HasLabels e (fun t => arcKey (n t)) (fun t => regionKey (T t)) W)
    (hG : HasGeometry e (fun t => regionKey (T t)) G) (hy : Runs e y)
    (hp : HasHeights e p) (hb : HasVertices e B) (hS : HasVertices e S)
    (ht : HasVertices e T) (hd : Runs e d) (hw : Runs e (fun t => trialCode (w t))) :
    Runs e (fun t => accepts hs (L t) (W t) (G t) (p t) (B t) (S t) (d t) (y t) (w t)) := by
  have k := trial_entry (w := w) hs hL hW hG hy hw
  have f := value_time (H := fun t => (w t).H) hp hb hS ht hd hw.fst
  exact ((((Runs.const 2).add hy).add (.const (1/100000000))).sub k).le f

def answer {m : ℕ} {x : Amount (Fin m)} {T : Finset (Fin m)} (r : Option (Trial x T)) :=
  r.map fun v => candidateCode v.H

theorem search_time (hs : Table.Bounds s)
    (hL : HasLabels e (fun t => arcKey (n t)) (fun t => regionKey (T t)) L)
    (hW : HasLabels e (fun t => arcKey (n t)) (fun t => regionKey (T t)) W)
    (hG : HasGeometry e (fun t => regionKey (T t)) G) (hy : Runs e y)
    (hp : HasHeights e p) (hb : HasVertices e B) (hS : HasVertices e S)
    (ht : HasVertices e T) (hd : Runs e d) (hc : Scan e C (fun _ => candidateCode))
    (hv : Scan e vs (fun t => regionKey (T t))) :
    Runs e (fun t => answer ((trials (C t) (vs t)).find?
      (accepts hs (L t) (W t) (G t) (p t) (B t) (S t) (d t) (y t)))) := by
  let ys := fun t => trials (C t) (vs t)
  let z := read ys e (fun _ => trialCode)
  have he : Runs z (fun t => e t.w) := (Runs.input _).fst
  have h := accepts_time (e := z) (L := fun t => L t.w) (W := fun t => W t.w)
    (G := fun t => G t.w) (p := fun t => p t.w) (B := fun t => B t.w)
    (S := fun t => S t.w) (T := fun t => T t.w) (w := fun t => t.item)
    (d := fun t => d t.w) (y := fun t => y t.w) hs
    (hL.base he) (hW.base he) (hG.base he) hy.capture hp.capture hb.capture hS.capture
    ht.capture hd.capture (Runs.item _ _ _)
  have a := (trials_time hc hv).filter (fun t =>
    accepts hs (L t) (W t) (G t) (p t) (B t) (S t) (d t) (y t)) h
  have heads := a.map (fun _ i => candidateCode i.H) (Runs.item _ _ _).fst
  apply (Runs.atIndex heads (.const 0)).congr
  intro t
  dsimp only
  rw [← List.head?_eq_getElem?,List.head?_map,List.head?_filter]
  rfl

end ATSP.Runtime.Decision
