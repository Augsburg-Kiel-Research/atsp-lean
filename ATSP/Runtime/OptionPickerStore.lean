/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGraph
public import ATSP.Runtime.PeelTime

/-! # Words used by the decomposition on a subdivided graph -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape.ShortPick
open ATSP.Machine ATSP.Local Decompose Pricing BoxLP
open Process.Journal (PathCode)

def encode {n : ℕ} (p : Piece (V n)) : PathCode :=
  (vertex n p.outside,vertex n p.start,p.tail.map (vertex n))

def entry {n : ℕ} (r : Piece (V n) × ℚ) := (encode r.1,r.2)

def store {n : ℕ} (s : Frame (V n)) : Storage :=
  (vector s.f,s.m,s.rows.map entry)

variable {n k D : ℕ}

theorem piece_size {p : Piece (V n)} (h : (p.start :: p.tail).Nodup) :
    bits (encode p) ≤ pieceSize (n+1) := by
  have hl : p.tail.length ≤ n+1 := by
    simpa [V] using List.Nodup.length_le_card (List.nodup_cons.mp h).2
  have ht : bits (p.tail.map (vertex n)) ≤ (n+1)*(2*(n+1)+1) :=
    bits_map hl fun i _ => (bits_nat (vertex n i)).trans_le (by rw [← equiv_val]; exact (equiv n i).isLt.le)
  rw [encode,bits_pair,bits_pair,bits_nat,bits_nat,pieceSize]
  rw [← equiv_val,← equiv_val]
  have hi := (equiv n p.outside).isLt
  have hj := (equiv n p.start).isLt
  omega

theorem store_size {z : Frame (V n)} {j : ℕ}
    (hz : Sized D (k+j) j z) (hj : j ≤ fuel (n+1)) :
    bits (store z) ≤ space (n+1) k := by
  let r := ratLength (k + fuel (n+1))
  have size {a : ℚ} (h : Scale D (k+j) a) : bits a ≤ r :=
    rat_size (h.mono (Nat.add_le_add_left hj k)).bits
  have h₁ : bits (vector z.f) ≤ (n+1)*(n+1)*(2*r+1) := by
    rw [vector_list]
    refine bits_map (by simp [BoxLP.Order.length,V]) ?_
    exact fun i _ => size (hz.small.flow i)
  have h₂ : bits (z.rows.map entry) ≤ fuel (n+1) * (2*(2*pieceSize (n+1)+1+r)+1) := by
    refine bits_map (hz.length.trans hj) ?_
    intro a ha
    obtain ⟨hl,hu⟩ := hz.saved a ha
    rw [entry,bits_pair]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (piece_size hl)) 1) (size hu)
  rw [store,bits_pair,bits_pair]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h₁) 1)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (size hz.small.demand)) 1) h₂)

end ATSP.Runtime.OptionTape.ShortPick
