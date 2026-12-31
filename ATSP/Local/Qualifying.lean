/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Graph
public import ATSP.Scale.Gates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Large reference loads give the two port systems in Lemma 5 -/

@[expose] public section
namespace ATSP.Local
open Finset ATSP.Path Prices Deletion Rank ATSP.Certificate.Tour

variable {V : Type*} [DecidableEq V] [Fintype V] {T B S : Finset V} {x φ : Amount V}
    {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V} {L : ℚ} {i j : V} {s : Scales.Row}

def load (s : Scales.Row) (d e : ℚ) := Scale.referenceQ Scales.rows s d e

/-- All rational inequalities needed to instantiate both systems of
labels follow from the strict threshold and the large-load branch. -/
theorem qualified {d e : ℚ} (hd : 0 < d) (he : d ≤ e) (hhalf : e < 1/2)
    (row : Scale.rowFor (1/e) 2 Scales.rows = some s)
    (large : 117/200 + 1/100000000 < load s d e) :
    s ∈ Scales.rows ∧ 27/100 ≤ d ∧ e ≤ Table.rate s.e ∧
      Table.offset < load s d e ∧ load s d e ≤ Table.rate s.l := by
  obtain ⟨D⟩ := Scale.certified (Scale.cuts {1/e})
  obtain ⟨w,hw,hm,_,_,_,hE,_,hl,_,hL⟩ := D.rational_row hd.le he (hd.trans_le he) hhalf
    (mem_singleton_self _)
  have heq : w = s := Option.some.inj (hw.symm.trans row)
  subst w
  have cast (n) : (Table.rate n : ℝ) = Scales.fraction n := by
    simp [Table.rate,Table.U,Scales.fraction]
  have threshold : Scale.eta + Scale.eps < (load s d e : ℝ) := by
    unfold Scale.eta Scale.allowance Scale.eps
    have le := (Rat.cast_lt (K := ℝ)).mpr large
    push_cast at le
    linarith
  have ht := D.lower_mass (d := d) (e := e) (by exact_mod_cast hd.le)
    (by exact_mod_cast he) (by unfold load at threshold; linarith only [threshold,hl])
  refine ⟨hm,?_,?_,?_,?_⟩
  · rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact ht.1.le
  · rw [← Rat.cast_le (K := ℝ),cast]
    exact hE
  · unfold Table.offset Certificate.Tour.B
    linarith only [large]
  · rw [← Rat.cast_le (K := ℝ),cast]
    exact hL

/-- Complete local data on a block using the two orientations of each
true arc label. -/
structure GenericData (x φ : Amount V) (Y : Shore B → ℚ) (S T : Finset V) (L : ℚ)
    (s : Scales.Row) where
  G : Table.Geometry T
  localInstance : Instance x T (localPrice Y S T L) G.length
  attain : ∀ u v : T, ∃ l, Route x T u v l ∧
    Network.charge (ATSP.Path.toll Y) u l = L * G.length u v
  R : Table.Labels (V × V) T s
  W : Table.Labels (V × V) T s
  input : Labels x T R.loc R.total
  output : Labels (rev x) T W.loc W.total
  mass_in : R.mass = incoming φ T
  mass_out : W.mass = outgoing φ T
  low_in : ∀ e, R.lo e = φ e * enters T e
  low_out : ∀ e, W.lo e = rev φ e * enters T e
  high_in : ∀ e, R.up e = (x e - φ e) * enters T e
  high_out : ∀ e, W.up e = (rev x e - rev φ e) * enters T e
  in_place : ∀ e, e.2 ∈ T → (R.loc e).val = e.2
  out_place : ∀ e, e.2 ∈ T → (W.loc e).val = e.2
  model : Table.Model R W G

/-- Extra inequalities supplied by the tour scale law. -/
structure Data (x φ : Amount V) (Y : Shore B → ℚ) (S T : Finset V) (L : ℚ)
    (s : Scales.Row) extends GenericData x φ Y S T L s where
  member : s ∈ Scales.rows
  positive : Table.offset < load s (incoming φ T) (outgoing φ T)
  level : load s (incoming φ T) (outgoing φ T) ≤ Table.rate s.l

theorem generic_data (ht : Block x Y S T) (h : System 0 (arcCost c) x Y π)
    (hx : TourFeasible x) (proper : T ≠ univ) (hi : i ∈ T) (hj : j ∈ T)
    (hdiam : Diameter x Y T i j L) (hl : 0 < L)
    (hn : ∀ e, 0 ≤ φ e) (hle : ∀ e, φ e ≤ x e)
    (he : incoming φ T ≤ outgoing φ T) (lower : 27/100 ≤ incoming φ T)
    (upper : outgoing φ T ≤ Table.rate s.e) (bounds : Table.Bounds s) :
    Nonempty (GenericData x φ Y S T L s) := by
  obtain ⟨G,inst,attain⟩ := geometry ht h hx proper hi hj hdiam hl
  obtain ⟨R,⟨input⟩,mi,li,ui,pi⟩ := arc_labels hx ht.inhabited proper hn hle lower (he.trans upper)
  obtain ⟨W,⟨output⟩,mo,lo,uo,po⟩ := arc_labels (φ := rev φ) (rev_feasible hx) ht.inhabited proper
    (fun _ => hn _) (fun _ => hle _) (lower.trans he) upper
  obtain ⟨model⟩ := Table.Model.exists_of_bounds bounds R W G
  exact ⟨⟨G,inst,attain,R,W,input,output,mi,mo,li,lo,ui,uo,pi,po,model⟩⟩

theorem data (ht : Block x Y S T) (h : System 0 (arcCost c) x Y π)
    (hx : TourFeasible x) (proper : T ≠ univ) (hi : i ∈ T) (hj : j ∈ T)
    (hdiam : Diameter x Y T i j L) (hl : 0 < L)
    (hn : ∀ e, 0 ≤ φ e) (hle : ∀ e, φ e ≤ x e)
    (hd : 0 < incoming φ T) (he : incoming φ T ≤ outgoing φ T) (hhalf : outgoing φ T < 1/2)
    (row : Scale.rowFor (1/outgoing φ T) 2 Scales.rows = some s)
    (large : 117/200 + 1/100000000 < load s (incoming φ T) (outgoing φ T)) :
    Nonempty (Data x φ Y S T L s) := by
  obtain ⟨member,lower,upper,positive,level⟩ := qualified hd he hhalf row large
  obtain ⟨m⟩ := generic_data ht h hx proper hi hj hdiam hl hn hle he lower upper
    (Table.bounds_of_mem member)
  exact ⟨⟨m,member,positive,level⟩⟩

end ATSP.Local
