/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Tree
public import ATSP.Reduction.States
import Mathlib.Tactic.Linarith

/-! # The prescribed-path step from the geometric decomposition -/

@[expose] public section
namespace ATSP.Reduction
open Cslib.Algorithms.Lean.TSP ATSP.Network

variable {V : Type*}

def full (s t : V) (xs : List V) : Piece V := ⟨s,xs++[t]⟩

theorem mem_full {s t : V} {xs : List V} (h : Spans s t xs) (i : V) :
    i ∈ (full s t xs).visits := by
  by_cases hs : i = s
  · exact hs ▸ List.mem_cons_self
  by_cases ht : i = t
  · simp [full,Piece.visits,ht]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (h _ hs ht))

theorem full_ports (s t : V) (xs : List V) : ports [full s t xs] = [(s,t)] := by
  simp [ports,full,Piece.ends,Piece.stop,Piece.finish_last]

theorem full_bill (c : DirectedMetric V) (s t : V) (xs : List V) :
    bill c [full s t xs] = walkCost c.cost s xs t := by
  simp [bill,full,Piece.cost,Piece.charge_last]

variable [Fintype V] [DecidableEq V]

def extract (s t : V) (fallback : List V) : Option (Entry V) → List V
  | some ⟨_,[p]⟩ => shortcut s t p.tail
  | _ => fallback

def step (c : DirectedMetric V) (solve : Finset V → V → List V)
    (b : ℕ) (s t : V) (xs : List V) : List V :=
  let keys := states (full s t xs).visits b
  let entries := table c solve keys (Fintype.card V)
  extract s t xs (winner c (Finset.univ,[(s,t)]) entries)

def Decomposes (c : DirectedMetric V) (b : ℕ) (s t : V) (α δ : ℚ) : Prop :=
  ∀ xs, Hamiltonian s t xs → ∀ ys, Hamiltonian s t ys →
    ∃ w, Decomp c (states (full s t xs).visits b) Finset.univ [full s t ys] w ∧
      (α+1)*w ≤ δ*(walkCost c.cost s ys t + walkCost c.cost s xs t)

variable {c : DirectedMetric V} {s t : V} {b : ℕ} {α δ : ℚ} {solve : Finset V → V → List V}

theorem extract_spec {e : Entry V} (h : e.Fits (Finset.univ,[(s,t)])) (xs : List V) :
    Hamiltonian s t (extract s t xs (some e)) ∧
      walkCost c.cost s (extract s t xs (some e)) t ≤ bill c e.walks := by
  rcases e with ⟨U,ps⟩
  obtain ⟨hk,hc⟩ := h
  change Covers U ps at hc
  obtain ⟨rfl,hp⟩ : U = Finset.univ ∧ ports ps = [(s,t)] := Prod.mk.inj hk
  cases ps with
  | nil => simp [ports] at hp
  | cons p ps =>
    cases ps with
    | cons => simp [ports] at hp
    | nil =>
      obtain ⟨hs,ht⟩ : p.start = s ∧ p.stop = t :=
        Prod.mk.inj (List.cons.inj hp).1
      subst s t
      have hh : Spans p.start p.stop p.tail := by
        intro i hi _
        have hm := hc i (Finset.mem_univ _)
        simpa [trace,Piece.visits,hi] using hm
      change Hamiltonian p.start p.stop (shortcut p.start p.stop p.tail) ∧
        walkCost c.cost p.start (shortcut p.start p.stop p.tail) p.stop ≤ bill c [p]
      rw [show bill c [p] = walkCost c.cost p.start p.tail p.stop by
        simp [bill,Piece.cost,charge_eq_walkCost,Piece.stop]]
      exact shortcut_spec c hh

theorem step_bound (ha : 1 ≤ α) (ho : TourOracle c α solve)
    (hd : Decomposes c b s t α δ) {xs ys : List V}
    (hx : Hamiltonian s t xs) (hy : Hamiltonian s t ys) :
    Hamiltonian s t (step c solve b s t xs) ∧
      walkCost c.cost s (step c solve b s t xs) t ≤
        α*walkCost c.cost s ys t + δ*(walkCost c.cost s ys t + walkCost c.cost s xs t) := by
  obtain ⟨w,tree,hw⟩ := hd xs hx ys hy
  obtain ⟨e,he,hk,hl⟩ := table_bound (n := Fintype.card V) ho ha tree (by simp)
  rw [full_ports] at hk
  rw [full_bill] at hl
  obtain ⟨f,hf,hb⟩ := winner_le (c := c) he ⟨hk,(table_fits he).2⟩
  obtain ⟨h₁,h₂⟩ := extract_spec (c := c) (winner_fits hf) xs
  unfold step
  dsimp only
  rw [hf]
  exact ⟨h₁,h₂.trans (hb.trans (hl.trans (add_le_add le_rfl hw)))⟩

theorem step_improves (ha : 1 ≤ α) (ho : TourOracle c α solve)
    (hd : Decomposes c b s t α δ) : Improves c s t α δ (step c solve b s t) :=
  fun _ hx => ⟨(step_bound ha ho hd hx hx).1,fun _ hy => (step_bound ha ho hd hx hy).2⟩

end ATSP.Reduction
