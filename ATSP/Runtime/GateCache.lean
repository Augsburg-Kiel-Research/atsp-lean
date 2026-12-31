/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateCases

/-! # Materializing plans by deletion index

Store a dependent entry at each index, including its type witness.
The active table is shared by all descendant LPs. The second table
is read by the port, tariff and wire routines.
-/

set_option synthInstance.maxSize 4096
@[expose] public section
namespace ATSP.Runtime.Gate
open Finset Prices Deletion Rank ATSP.Path Scaled Local

variable {n : ℕ} {α : Fin n → Type}

structure Cache (α : Fin n → Type) where
  rows : Vector (Σ i, α i) n
  key : ∀ i : Fin n, rows[i.val].1 = i

def tabulate (f : ∀ i, α i) : Cache α :=
  ⟨Vector.ofFn (fun i => ⟨i,f i⟩),fun i => by simp⟩

def Cache.read (c : Cache α) (i : Fin n) : α i :=
  (c.key i) ▸ c.rows[i.val].2

theorem read_eq (f : ∀ i, α i) (i : Fin n) : (tabulate f).read i = f i := by
  have aux (v : Σ j, α j) (e : v.1 = i) (h : v = ⟨i,f i⟩) : (e ▸ v.2 : α i) = f i := by
    subst v
    rfl
  exact aux _ ((tabulate f).key i) (by simp [tabulate])

variable {V : Type} [DecidableEq V] [Fintype V] {B S : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {σ τ C : ℚ} {f : Fin n → Node x Y}
    {F : Control f S} {i : Fin n} {P : Finset ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {r : Fin n → Line} {z : Data V}

structure Pending (F : Control f S) (i : Fin n) (P : Finset ℚ) (σ τ C : ℚ) where
  result : Option (ActivePlan F i P σ τ C)
  present : Awake F (low F P) i → result.isSome

def Pending.get (u : Pending F i P σ τ C) (h : Awake F (low F P) i) : ActivePlan F i P σ τ C :=
  u.result.get (u.present h)

def prepare (o : Oracle V) (hz : Valid (f i) z) (v : ValidPattern F P σ τ)
    (sys : System 0 (arcCost c) x Y π) {s : Line} (hr : Oriented F i s) :
    Pending F i P σ τ (evalAt s P σ) :=
  if ha : enabled F i P false = true then
    ⟨some (active o hz v (hr.live v sys (enabled_eq.mp ha))),fun _ => rfl⟩
  else ⟨none,fun h => False.elim (ha (enabled_eq.mpr h))⟩

end ATSP.Runtime.Gate
