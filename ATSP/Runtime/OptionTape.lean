/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.VisitRun
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Numbering the new vertex and the original vertices of a subdivided instance -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine BoxLP

abbrev V (n : ℕ) := Option (Fin n)

def equiv (n : ℕ) : V n ≃ Fin (n+1) := (finSuccEquiv n).symm

def vertex (n : ℕ) : V n ↪ ℕ where
  toFun i := i.elim 0 (fun j => j.val+1)
  inj' := by
    rintro (_|i) (_|j) <;> simp [Option.elim,Fin.val_inj]

@[simp] theorem vertex_none (n : ℕ) : vertex n none = 0 := rfl
@[simp] theorem vertex_some {n : ℕ} (i : Fin n) : vertex n (some i) = i.val+1 := rfl

theorem equiv_val {n : ℕ} (i : V n) : (equiv n i).val = vertex n i := by
  cases i <;> simp [equiv]

def order (n : ℕ) := (BoxLP.finOrder n).option.items

def vector {n : ℕ} (a : Amount (V n)) :=
  (order n).flatMap fun i => (order n).map fun j => a (i,j)

abbrev HasGraph {Ω : Type*} {R : Type} [Code R] (e : Ω → R)
    {n : Ω → ℕ} (a : ∀ t, Amount (V (n t))) :=
  Runs e (fun t => (n t,vector (a t)))

abbrev HasVertices {Ω : Type*} {R : Type} [Code R] (e : Ω → R)
    {n : Ω → ℕ} (S : ∀ t, Finset (V (n t))) :=
  HasSet e (fun t => vertex (n t)) S

abbrev HasFamily {Ω : Type*} {R : Type} [Code R] (e : Ω → R)
    {n : Ω → ℕ} (A : ∀ t, Finset (Finset (V (n t)))) :=
  HasSet e (fun t => pack (vertex (n t))) A

abbrev HasOrder {Ω : Type*} {R : Type} [Code R] (e : Ω → R)
    {n : Ω → ℕ} (L : ∀ t, List (V (n t))) :=
  Scan e L (fun t => vertex (n t))

def describe {n : ℕ} (w : Process.Walk (V n)) :=
  (vertex n w.1,vertex n w.2.1,w.2.2.map (vertex n))

def output {n : ℕ} (a : Process.Record (V n)) : Process.Journal.Output :=
  (pack (vertex n) a.prior,pack (vertex n) a.zone,pack (vertex n) a.region,
    vector a.lower,describe a.path)

abbrev HasRecords {Ω : Type} {R : Type} [Code R] (e : Ω → R) {n l : Ω → ℕ}
    {B D : ∀ t, Finset (V (n t))} {x : ∀ t, Amount (V (n t))}
    {y : ∀ t, Prices.Shore (B t) → ℚ} {w : ∀ t, Fin (l t) → Deletion.Node (x t) (y t)}
    (G : ∀ t, Deletion.Control (w t) (D t)) :=
  Scan e (fun t => Process.records (G t)) (fun _ => output)

def PickerTime {Ω : Type} {R : Type} [Code R] (e : Ω → R) {n : Ω → ℕ}
    (pick : ∀ t, Process.Picker (V (n t))) : Prop :=
  ∀ {Γ D : Type} [Code D] {z : Γ → D} (f : Γ → Ω)
    {U W : ∀ t, Finset (V (n (f t)))} {q : ∀ t, Amount (V (n (f t)))} {b : Γ → Bool},
    Runs z (fun t => e (f t)) → HasVertices z U → HasVertices z W → HasGraph z q →
      Runs z b → Runs z (fun t => describe (pick (f t) (U t) (W t) (q t) (b t)))

end ATSP.Runtime.OptionTape
