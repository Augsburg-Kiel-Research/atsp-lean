/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeThresholds

/-! # Exact selection of the common scale and orientation

The endpoint scan is strict, so a tie favors the last test in the
original order, including the default at scale two. Reversing the
candidate list before taking the first maximum implements this rule.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
@[expose] public section
namespace ATSP.Runtime.GateTape
open ATSP.Machine Pricing Reach Local Gate Deletion Scaled Scale

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {B D : ∀ u, Finset (Fin (n u))} {x : ∀ u, Amount (Fin (n u))}
    {y : ∀ u, Prices.Shore (B u) → ℚ} {w : ∀ u, Fin (l u) → Node (x u) (y u)}
    {G : ∀ u, Control (w u) (D u)} {I J : ∀ u, Fin (l u)}
    {Q : Ω → Finset ℚ} {q : Ω → Test} {r : ∀ u, Fin (l u) → Local.Lines}
    {K : Ω → ℚ}

def FeesTime (e : Ω → R) {l : Ω → ℕ} (r : ∀ u, Fin (l u) → Local.Lines) : Prop :=
  ∀ {Γ A : Type} [Code A] {z : Γ → A} (f : Γ → Ω) {Q : Γ → Finset ℚ} (o : Bool),
    Runs z (fun t => e (f t)) → HasSet z (fun _ => number) Q →
      Scan z (fun t => List.finRange (l (f t))) (fun t i => r (f t) i (Q t) o)

theorem FeesTime.base (hf : FeesTime e r) {Γ A : Type} [Code A] {z : Γ → A}
    {f : Γ → Ω} (h : Runs z (fun t => e (f t))) :
    FeesTime z (fun t => r (f t)) := by
  intro Δ C inst w g T o hw ht
  exact hf (f ∘ g) o (h.base (p := g) hw) ht

theorem score_time (o : Bool) (hq : HasSet e (fun _ => number) Q) (h : Runs e q)
    (hf : FeesTime e r) (hk : Runs e K) :
    Runs e (fun u => (q u).1 * K u + ∑ i, evaluate (r u i) (Q u) (q u) o) := by
  have H := hf id o (Runs.input e) (pattern_time hq h)
  have he := Runs.select H (fun u a => a.1 + (q u).1 * a.2)
    (Runs.slot.fst.add (h.fst.capture.mul Runs.slot.snd))
  apply (h.fst.mul hk).add
  apply he.sum.congr
  intro u
  rw [List.map_map,← List.sum_toFinset _ (List.nodup_finRange _),
    Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (List.mem_finRange i))]
  rfl

theorem scan_eq (c : Test → ℚ) (L : List Test) :
    ((2,false) :: L.reverse).argmax (fun p => - c p) = some (Scale.scan c L) := by
  induction L with
  | nil => rfl
  | cons p l ih =>
    rw [List.reverse_cons,← List.cons_append,List.argmax_concat,ih,Scale.scan]
    simp only [neg_lt_neg_iff]
    split <;> rfl

theorem search_time (hq : HasSet e (fun _ => number) Q) (hf : FeesTime e r) (hk : Runs e K) :
    Runs e (fun u => Local.winner (Q u) (r u) (K u)) := by
  let c := fun u (q : Test) o => q.1*K u + ∑ i, evaluate (r u i) (Q u) q o
  let a := fun u q => min (c u q false) (c u q true)
  let L := fun u => (2,false) :: (candidates (Q u)).reverse
  have hL : Runs e L := (Runs.const _).cons (candidates_time hq).reverse
  let z := read L e (fun _ i => i)
  have hi : Runs z (fun u => u.item) := Runs.item _ _ _
  have g : FeesTime z (fun u => r u.w) := hf.base (f := Cursor.w) (Runs.input e).capture
  have cost (o : Bool) : Runs z (fun u => c u.w u.item o) :=
    score_time o hq.capture hi g hk.capture
  have hmax := hL.records.maxRecord (fun u i => - a u i) ((cost false).min (cost true)).neg
  have hw : Runs e (fun u => Scale.scan (a u) (candidates (Q u))) := by
    apply (hmax.getD (.const (2,false))).congr
    intro u
    dsimp only [L]
    rw [scan_eq]
    rfl
  exact hw.pair ((score_time true hq hw hf hk).lt (score_time false hq hw hf hk))

theorem winner_time (hx : HasGraph e x) (hg : HasRecords e G) (hf : FeesTime e r)
    (hk : Runs e K) :
    Runs e (fun u => Local.winner (thresholds (G u)) (r u) (K u)) :=
  search_time (thresholds_time hx hg) hf hk

end ATSP.Runtime.GateTape
