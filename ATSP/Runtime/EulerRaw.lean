/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerTables

/-! # The complete raw decision search on arbitrary lists of certified candidates -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
namespace ATSP.Runtime.Decision
open ATSP.Machine Pricing Reach Prices.Compact ATSP.Certificate.Tour Process.Journal Rank

noncomputable section
open scoped Classical
section
variable {m : ℕ} (L : List (Fin m)) (full : ∀ i, i ∈ L) (x φ : Amount (Fin m))
    (p : Point (Fin m)) (B S T : Finset (Fin m)) (C : List (Local.Candidate x T))

def onScale (i : T) (d : ℚ) (w : Option Scales.Row) : Option PathCode :=
  match w with
  | none => none
  | some s =>
    if h : s ∈ Scales.rows then
      if 0 < incoming φ T ∧ incoming φ T ≤ outgoing φ T ∧ outgoing φ T < 1/2 ∧
          117/200 + 1/100000000 < Local.load s (incoming φ T) (outgoing φ T) then
        answer (usingTables (Table.bounds_of_mem h) p B S d
          (Local.load s (incoming φ T) (outgoing φ T)) C (vertices T L)
          (checkGeometry L full T (normalized L x T (Sparse.edge p B) d))
          (checkPorts x φ T i s) (checkPorts (rev x) (rev φ) T i s))
      else none
    else none

def onPair (a : Fin m × Fin m) :=
  if hi : a.1 ∈ T then
    onScale L full x φ p B S T C ⟨a.1,hi⟩ (Paths.dist L x T (Sparse.edge p B) a)
      (Scale.rowFor (1/outgoing φ T) 2 Scales.rows)
  else none

theorem raw_pair (a : Fin m × Fin m)
    (ha : Paths.farthest L x T (Sparse.edge p B) = some a) :
    answer (raw L full x φ p B S T C) = onPair L full x φ p B S T C a := by
  unfold raw onPair
  rw [ha]
  dsimp only
  split
  · split
    · next he => rw [he]; rfl
    · next s he =>
      conv_rhs => rw [he,onScale]
      split
      · next h =>
        have hm := (Local.qualified h.1 h.2.1 h.2.2.1 he h.2.2.2).1
        rw [dite_eq_left hm]
        rfl
      · next h =>
        split
        · rfl
        rfl
  rfl

end

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x φ : ∀ t, Amount (Fin (n t))} {B S T : ∀ t, Finset (Fin (n t))}
    {p : ∀ t, Point (Fin (n t))} {i : ∀ t, T t} {r : ∀ t, Fin (n t)}
    {L : ∀ t, List (Fin (n t))} {C : ∀ t, List (Local.Candidate (x t) (T t))}
    {d : Ω → ℚ} {q : ∀ t, Fin (n t) × Fin (n t)}

theorem scale_time (full : ∀ t i, i ∈ L t) (hl : HasOrder e L)
    (hx : HasGraph e x) (hφ : HasGraph e φ) (hp : HasHeights e p) (hb : HasVertices e B)
    (hS : HasVertices e S) (ht : HasVertices e T) (hi : Runs e (fun t => (i t).val.val))
    (hd : Runs e d) (hc : Scan e C (fun _ => candidateCode)) (w : Option Scales.Row) :
    Runs e (fun t => onScale (L t) (full t) (x t) (φ t) (p t) (B t) (S t) (T t)
      (C t) (i t) (d t) w) := by
  cases w with
  | none => exact .const none
  | some s =>
    by_cases h : s ∈ Scales.rows
    · have a := EulerPaths.incoming_time hφ ht
      have b := EulerPaths.outgoing_time hφ ht
      have y := EulerPaths.load_time s a b
      have gate := ((Runs.const 0).lt a).conj ((a.le b).conj ((b.lt (.const (1/2))).conj
        ((Runs.const (117/200 + 1/100000000)).lt y)))
      have g := normalized_time (y := p) (B := B) hl hx ht (hp.list hb) hd
      have t := tables_time (i := i) (Table.bounds_of_mem h) full hl hx hφ hp hb hS ht hi hd y hc g
      apply (gate.branch t (.const none)).congr
      intro u
      rw [onScale,dite_eq_left h]
    · apply (Runs.const none).congr
      intro u
      rw [onScale,dite_eq_right h]

theorem pair_time (full : ∀ t i, i ∈ L t) (hl : HasOrder e L)
    (hx : HasGraph e x) (hφ : HasGraph e φ) (hp : HasHeights e p) (hb : HasVertices e B)
    (hS : HasVertices e S) (ht : HasVertices e T) (hq : Runs e (fun t => EulerPaths.arc (q t)))
    (hc : Scan e C (fun _ => candidateCode)) :
    Runs e (fun t => onPair (L t) (full t) (x t) (φ t) (p t) (B t) (S t) (T t) (C t) (q t)) := by
  have hd := EulerPaths.dist_time (p := p) (B := B) (s := fun t => (q t).1)
    (t := fun t => (q t).2) hl hx ht (hp.list hb) hq.fst hq.snd
  apply Runs.split (ht.mem (i := fun t => (q t).1) hq.fst)
  · let Q := {t // (q t).1 ∈ T t}
    let f : Q → Ω := Subtype.val
    let j : ∀ t : Q, T (f t) := fun t => ⟨(q (f t)).1,t.property⟩
    let g := fun t : Q => onScale (L (f t)) (full (f t)) (x (f t)) (φ (f t)) (p (f t))
      (B (f t)) (S (f t)) (T (f t)) (C (f t)) (j t)
      (Paths.dist (L (f t)) (x (f t)) (T (f t)) (Sparse.edge (p (f t)) (B (f t))) (q (f t)))
    have run (w) : Runs (fun t => e (f t)) (fun t => g t w) :=
      scale_time (i := j) (fun t => full (f t)) (hl.reindex f) (hx.reindex f) (hφ.reindex f)
        (hp.reindex f) (hb.reindex f) (hS.reindex f) (ht.reindex f) (hq.fst.reindex f)
        (hd.reindex f) (hc.reindex f) w
    have y := (EulerPaths.outgoing_time hφ ht).reindex f
    apply (EulerPaths.scale_row_time Scales.rows 2 ((Runs.const 1).div y) (g := g) run).congr
    intro t
    rw [onPair,dite_eq_left t.property]
  · apply (Runs.const none).congr
    intro t
    rw [onPair,dite_eq_right t.property]

theorem raw_time (full : ∀ t i, i ∈ L t) (hr : Runs e (fun t => (r t).val))
    (hl : HasOrder e L) (hx : HasGraph e x) (hφ : HasGraph e φ)
    (hp : HasHeights e p) (hb : HasVertices e B) (hS : HasVertices e S)
    (ht : HasVertices e T) (hc : Scan e C (fun _ => candidateCode)) :
    Runs e (fun t => answer (raw (L t) (full t) (x t) (φ t) (p t) (B t) (S t) (T t) (C t))) := by
  let a := fun t => Paths.farthest (L t) (x t) (T t) (Sparse.edge (p t) (B t))
  let q := fun t => (a t).getD (r t,r t)
  have f := EulerPaths.farthest_time (p := p) (B := B) hl hx ht (hp.list hb)
  have k := EulerPaths.chosen_pair (p := p) (B := B) hl hx ht (hp.list hb) hr
  have z := pair_time (q := q) full hl hx hφ hp hb hS ht k hc
  apply ((f.equal (.const none)).branch (.const none) z).congr
  intro t
  dsimp only [q,a]
  cases h : Paths.farthest (L t) (x t) (T t) (Sparse.edge (p t) (B t)) with
  | none => rw [raw,h]; rfl
  | some ij =>
    rw [raw_pair _ _ _ _ _ _ _ _ _ ij h]
    rfl

end
end ATSP.Runtime.Decision
