/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Diameter
public import ATSP.Runtime.Sparse
public import ATSP.Local.Choices

/-! # Deciding whether a block needs the nonordinary walk

One diameter computation and a search of the fixed rational scale
table replace the existential tests in the decision rule.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.Paths
open Finset ATSP.Path Network Deletion Prices Local Certificate.Tour

variable {V : Type*} [DecidableEq V] [Fintype V] {x : Amount V}
    {B D S : Finset V} {Y : Shore B → ℚ} {L : List V}

def level (L : List V) (x : Amount V) (D : Finset V) (c : V → V → ℚ) :=
  match farthest L x D c with
  | none => 0
  | some p => dist L x D c p

theorem level_spec (full : ∀ i, i ∈ L) (hn : ∀ R, 0 ≤ Y R) (hd : Block x Y S D) :
    0 < level L x D (toll Y) ↔
      ∃ i ∈ D, ∃ j ∈ D, ∃ a, Diameter x Y D i j a ∧ 0 < a := by
  obtain ⟨i,j,he,hi,hj,hs⟩ := diameter_spec full hn hd
  rw [level,he]
  constructor
  · exact fun h => ⟨i,hi,j,hj,_,hs,h⟩
  · rintro ⟨u,hu,v,hv,a,ha,hpos⟩
    obtain ⟨l,hl,hc⟩ := hs.bounded u hu v hv
    exact hpos.trans_le ((ha.attained l hl).trans hc)

def expensive (d e : ℚ) : Bool :=
  match Scale.rowFor (1/e) 2 Scales.rows with
  | none => false
  | some a => decide (117/200 + 1/100000000 < Local.load a d e)

theorem expensive_spec (d e : ℚ) :
    expensive d e = true ↔ ∃ a, Scale.rowFor (1/e) 2 Scales.rows = some a ∧
      117/200 + 1/100000000 < Local.load a d e := by
  unfold expensive
  cases Scale.rowFor (1/e) 2 Scales.rows <;> simp

def needs (L : List V) (x φ : Amount V) (D : Finset V) (c : V → V → ℚ) : Bool :=
  decide (0 < level L x D c) && decide (0 < incoming φ D) &&
    decide (outgoing φ D < 1/2) && expensive (incoming φ D) (outgoing φ D)

theorem needs_spec (full : ∀ i, i ∈ L) (hn : ∀ R, 0 ≤ Y R) (hd : Block x Y S D) (φ : Amount V) :
    needs L x φ D (toll Y) = true ↔ Needs x φ Y D := by
  simp only [needs,Bool.and_eq_true,decide_eq_true_eq,level_spec full hn hd,expensive_spec,
    and_assoc,Needs]

theorem compact_test {p : Prices.Compact.Point V} (full : ∀ i, i ∈ L)
    (hn : ∀ R, 0 ≤ Prices.Compact.prices p B R) (hd : Block x (Prices.Compact.prices p B) S D)
    (φ : Amount V) :
    needs L x φ D (Sparse.edge p B) = true ↔ Needs x φ (Prices.Compact.prices p B) D := by
  rw [Sparse.edge_eq]
  exact needs_spec full hn hd φ

end ATSP.Runtime.Paths
