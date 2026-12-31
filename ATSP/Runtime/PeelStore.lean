/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PeelFrame
public import ATSP.Runtime.VisitRun

/-! # A polynomial bound on all live words of the peeling loop -/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
@[expose] public section
namespace ATSP.Runtime.Decompose
open ATSP.Machine ATSP.Local Pricing BoxLP
open Process.Journal (PathCode)

abbrev Storage := List ℚ × ℚ × List (PathCode × ℚ)

def encode {n : ℕ} (p : Piece (Fin n)) : PathCode :=
  (p.outside.val,p.start.val,p.tail.map Fin.val)

def entry {n : ℕ} (r : Piece (Fin n) × ℚ) := (encode r.1,r.2)

def store {n : ℕ} (s : Frame (Fin n)) : Storage :=
  (Flat.vector s.f,s.m,s.rows.map entry)

def pieceSize (n : ℕ) := 2*n+1 + (2*n+1 + n*(2*n+1))
def space (n k : ℕ) :=
  let r := ratLength (k + fuel n)
  2*(n*n*(2*r+1))+1 + (2*r+1 + fuel n * (2*(2*pieceSize n+1+r)+1))

variable {n k D : ℕ}

theorem piece_size {p : Piece (Fin n)} (h : (p.start :: p.tail).Nodup) :
    bits (encode p) ≤ pieceSize n := by
  have hl : p.tail.length ≤ n := by
    simpa using List.Nodup.length_le_card (List.nodup_cons.mp h).2
  have ht : bits (p.tail.map Fin.val) ≤ n*(2*n+1) :=
    bits_map hl fun i _ => (bits_nat i.val).trans_le i.isLt.le
  rw [encode,bits_pair,bits_pair,bits_nat,bits_nat,pieceSize]
  have hi := p.outside.isLt
  have hj := p.start.isLt
  omega

theorem store_size {z : Frame (Fin n)} {j : ℕ}
    (hz : Sized D (k+j) j z) (hj : j ≤ fuel n) :
    bits (store z) ≤ space n k := by
  let r := ratLength (k + fuel n)
  have size {a : ℚ} (h : Scale D (k+j) a) : bits a ≤ r :=
    rat_size (h.mono (Nat.add_le_add_left hj k)).bits
  have h₁ : bits (Flat.vector z.f) ≤ n*n*(2*r+1) := by
    refine bits_map (by rw [Order.length,Fintype.card_prod,Fintype.card_fin]) ?_
    exact fun i _ => size (hz.small.flow i)
  have h₂ : bits (z.rows.map entry) ≤ fuel n * (2*(2*pieceSize n+1+r)+1) := by
    refine bits_map (hz.length.trans hj) ?_
    intro a ha
    obtain ⟨hl,hu⟩ := hz.saved a ha
    rw [entry,bits_pair]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (piece_size hl)) 1) (size hu)
  rw [store,bits_pair,bits_pair]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h₁) 1)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (size hz.small.demand)) 1) h₂)

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {m l : Ω → ℕ}

theorem fuel_time (hn : Runs e m) : Runs e (fun x => fuel (m x)) :=
  (hn.times hn).plus (.const 1)

theorem space_time (hn : Runs e m) (hk : Runs e l) :
    Runs e (fun x => space (m x) (l x)) := by
  have two := Runs.const (e := e) (2 : ℕ)
  have f := fuel_time hn
  have y := (hk.plus f).plus (.const 1)
  have r := ((two.times y).plus y).plus (.const 3)
  have u := (two.times hn).plus (.const 1)
  have p := u.plus (u.plus (hn.times u))
  have b := ((two.times p).plus (.const 1)).plus r
  have a := (two.times r).plus (.const 1)
  exact ((two.times ((hn.times hn).times a)).plus (.const 1)).plus
    (a.plus (f.times ((two.times b).plus (.const 1))))

end ATSP.Runtime.Decompose
