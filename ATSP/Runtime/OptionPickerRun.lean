/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionPickerTrials
public import ATSP.Runtime.OptionPickerTables

/-! # Uniform reconstruction of the complete short trial and rate -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape.ShortPick
open ATSP.Machine ATSP.Path ATSP.Certificate.Tour
open Decision (HasGeometry HasLabels model point checkGeometry checkPorts normalized Distances)
open Rank

section
variable {m : ℕ} {S T : Finset (V m)} {x φ : Amount (V m)}
    {Y : Prices.Shore ({none} : Finset (V m)) → ℚ} {L : List (V m)}
    {edge : V m → V m → ℚ} {As : List (Finset (V m))} {book : Pricing.Ledger}

def attempt (L : List (V m)) (full : ∀ i, i ∈ L) (x φ : Amount (V m))
    (edge : V m → V m → ℚ) (As : List (Finset (V m))) (S T : Finset (V m))
    (book : Pricing.Ledger) (Q : Finset ℚ) (o : Bool)
    (d : ℚ) (i : T) : Option (Result m) :=
  let U := As.filter fun R => decide (Disjoint R S ∧ R ⊆ T)
  let D := normalized L x T edge d
  let C := (generated L U x T (Decision.vertices T L.dedup) D).filterMap (Decision.certify x T)
  tables book (Decision.relevant As.toFinset S T) d φ Q o C
    (checkGeometry L full T D)
    (checkPorts x φ T i Short.row)
    (checkPorts (rev x) (rev φ) T i Short.row)

def inspect (L : List (V m)) (full : ∀ i, i ∈ L) (x φ : Amount (V m))
    (edge : V m → V m → ℚ) (As : List (Finset (V m))) (S T : Finset (V m))
    (book : Pricing.Ledger) (Q : Finset ℚ) (o : Bool)
    (d : ℚ) (q : V m × V m) : Option (Result m) :=
  if hi : q.1 ∈ T then attempt L full x φ edge As S T book Q o d ⟨q.1,hi⟩ else none

def trial (L : List (V m)) (full : ∀ i, i ∈ L) (x φ : Amount (V m))
    (edge : V m → V m → ℚ) (As : List (Finset (V m))) (S T : Finset (V m))
    (book : Pricing.Ledger) (Q : Finset ℚ) (o : Bool) : Result m :=
  (inspect L full x φ edge As S T book Q o (Paths.level L x T edge)
    ((Paths.farthest L x T edge).getD (none,none))).getD ((none,none,[]),0,0)
end

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x φ : ∀ t, Amount (V (n t))} {S T : ∀ t, Finset (V (n t))}
    {A : ∀ t, Finset (Finset (V (n t)))} {As : ∀ t, List (Finset (V (n t)))}
    {d : Ω → ℚ} {v : ∀ t, V (n t)} {l L : ∀ t, List (V (n t))}
    {edge : ∀ t, V (n t) → V (n t) → ℚ} {book : Ω → Pricing.Ledger}
    {Q : Ω → Finset ℚ} {H : ∀ t, Local.Candidate (x t) (T t)}
    {W Z : ∀ t, Table.Labels (V (n t) × V (n t)) (T t) Short.row}
    {G : ∀ t, Table.Geometry (T t)}
variable {C : ∀ t, List (Local.Candidate (x t) (T t))}
    {i : ∀ t, T t} {q : ∀ t, V (n t) × V (n t)}

theorem normalized_time (hl : HasOrder e L) (hx : HasGraph e x) (ht : HasVertices e T)
    (hb : Runs e book) (he : ∀ t i j, Pricing.tollAt (book t) (vertex (n t) i) (vertex (n t) j) = edge t i j) (hd : Runs e d) :
    Distances e (fun t => regionKey (T t))
      (fun t => normalized (L t) (x t) (T t) (edge t) (d t)) := by
  constructor
  intro Δ C inst r p i j hr hi hj
  exact (dist_time (e := r) (L := fun t => L (p t)) (x := fun t => x (p t))
    (D := fun t => T (p t)) (edge := fun t => edge (p t)) (book := fun t => book (p t))
    (s := fun t => (i t).val) (t := fun t => (j t).val)
    (hl.base hr) (hx.base hr) (ht.base hr) (hb.base hr) (fun t => he (p t)) hi hj).div (hd.base hr)

theorem attempt_time (full : ∀ t i, i ∈ L t) (ho : HasOrder e L)
    (hx : HasGraph e x) (hφ : HasGraph e φ) (ha : HasShores e As)
    (hb : Runs e book) (he : ∀ t i j, Pricing.tollAt (book t) (vertex (n t) i) (vertex (n t) j) = edge t i j)
    (hs : HasVertices e S) (ht : HasVertices e T)
    (hq : HasSet e (fun _ => Pricing.number) Q) (o : Bool)
    (hd : Runs e d) (hi : Runs e (fun t => vertex (n t) (i t).val)) :
    Runs e (fun t => (attempt (L t) (full t) (x t) (φ t) (edge t) (As t) (S t)
      (T t) (book t) (Q t) o (d t) (i t)).map stamp) := by
  have K : HasOrder e (fun t => (L t).dedup) :=
    (Runs.dedup ho).congr fun t => List.dedup_map_of_injective (vertex (n t)).injective _
  let z := read As e (fun t => pack (vertex (n t)))
  have j : HasVertices z (fun t => t.item) := Runs.item _ _ _
  have s : HasVertices z (fun t => S t.w) := hs.capture
  have u : HasVertices z (fun t => T t.w) := ht.capture
  have a := ha.filter (fun t R => decide (Disjoint R (S t) ∧ R ⊆ T t))
    ((disjoint_time j s).conj (j.subset u))
  have D := normalized_time ho hx ht hb he hd
  have C := certified_time hx ht (generate_time ho hx ht a (vertices_time ht K) D)
  exact tables_time (i := i) full ho hx hφ hb
    (relevant_time (ha.toSet (a := fun t => pack (vertex (n t)))) hs ht)
    ht hd hq o hi C D

theorem inspect_time (full : ∀ t i, i ∈ L t) (ho : HasOrder e L)
    (hx : HasGraph e x) (hφ : HasGraph e φ) (ha : HasShores e As)
    (hb : Runs e book) (he : ∀ t i j, Pricing.tollAt (book t) (vertex (n t) i) (vertex (n t) j) = edge t i j)
    (hs : HasVertices e S) (ht : HasVertices e T)
    (hq : HasSet e (fun _ => Pricing.number) Q) (o : Bool)
    (hd : Runs e d) (hi : Runs e (fun t => OptionTape.arc (q t))) :
    Runs e (fun t => (inspect (L t) (full t) (x t) (φ t) (edge t) (As t) (S t)
      (T t) (book t) (Q t) o (d t) (q t)).map stamp) := by
  apply Runs.split (ht.mem (i := fun t => (q t).1) hi.fst)
  · let U := {t // (q t).1 ∈ T t}
    let f : U → Ω := Subtype.val
    let j : ∀ t : U, T (f t) := fun t => ⟨(q (f t)).1,t.property⟩
    apply (attempt_time (i := j) (edge := fun t => edge (f t)) (fun t => full (f t))
      (ho.reindex f) (hx.reindex f) (hφ.reindex f) (ha.reindex f) (hb.reindex f)
      (fun t => he (f t)) (hs.reindex f) (ht.reindex f) (hq.reindex f) o
      (hd.reindex f) (hi.fst.reindex f)).congr
    intro t
    rw [inspect,dite_eq_left t.property]
  · apply (Runs.const none).congr
    intro t
    rw [inspect,dite_eq_right t.property]
    rfl

theorem trial_time (full : ∀ t i, i ∈ L t) (ho : HasOrder e L)
    (hx : HasGraph e x) (hφ : HasGraph e φ) (ha : HasShores e As)
    (hb : Runs e book) (he : ∀ t i j, Pricing.tollAt (book t) (vertex (n t) i) (vertex (n t) j) = edge t i j)
    (hs : HasVertices e S) (ht : HasVertices e T)
    (hq : HasSet e (fun _ => Pricing.number) Q) (o : Bool) :
    Runs e (fun t => stamp (trial (L t) (full t) (x t) (φ t) (edge t) (As t)
      (S t) (T t) (book t) (Q t) o)) := by
  have d := level_time ho hx ht hb he (s := fun _ => none) (.const 0)
  have i := chosen_pair ho hx ht hb he (s := fun _ => none) (.const 0)
  apply ((inspect_time full ho hx hφ ha hb he hs ht hq o d i).getD
    (.const ((0,0,[]),0,0))).congr
  intro t
  unfold trial
  cases inspect (L t) (full t) (x t) (φ t) (edge t) (As t) (S t) (T t) (book t) (Q t) o
    (Paths.level (L t) (x t) (T t) (edge t))
    ((Paths.farthest (L t) (x t) (T t) (edge t)).getD (none,none)) <;> rfl

end ATSP.Runtime.OptionTape.ShortPick
