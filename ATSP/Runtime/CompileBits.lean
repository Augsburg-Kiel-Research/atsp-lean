/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Compile
public import ATSP.Runtime.OrderedBits
public import ATSP.Runtime.BoundDecoded
public import ATSP.Runtime.TariffLPBits

/-! # Binary input lengths from compact heights and gate tariffs

Each physical toll sums at most the square of the number of vertices
many terms. Only the compact height entries and the tariff entries
enter the cost bound.
-/

set_option synthInstance.maxSize 2048
@[expose] public section
namespace ATSP.Runtime.Compile
open Scaled Network Prices Prices.Compact
open ATSP.Runtime.Compact (Bits)
open ATSP.Prices.Compact.TariffLP (product_bits)
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n k h d m : ℕ} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ} {p : Point V} {a : Fin n → Tariff V}

def edgeBits (v d : ℕ) := (Bound.decodedLength v d + 1 + 1 + 1) * v^2

theorem edge_bits (B : Finset V) (hp : ∀ t v, Bits (p.height t v) d) (i j : V) :
    Bits (Sparse.edge p B i j) (edgeBits (Fintype.card V) d) := by
  have one (R : Shore B) (e : V × V) : Bits (enters R.val e) 0 :=
    Bits.ite Bits.one (Bits.zero _)
  have half : Bits (2 : ℚ)⁻¹ 1 := by
    simp [Bits, Rat.num_inv, Rat.den_inv]
    decide
  unfold Sparse.edge edgeBits
  refine (Bound.sum_bits _ _ (k := Bound.decodedLength (Fintype.card V) d + 1 + 1) ?_).mono
    (Nat.mul_le_mul_left _ (Sparse.count p B))
  intro R _
  rw [div_eq_mul_inv]
  exact product_bits (product_bits (Bound.price_bits hp R)
    ((one R (i,j)).add (one R (j,i)))) half

structure TariffBits (a : Fin n → Tariff V) (h : ℕ) : Prop where
  enter : ∀ i v g, Bits ((a i).enter v g) h
  leave : ∀ i v g, Bits ((a i).leave v g) h
  center : ∀ i g, Bits ((a i).central g) h

theorem prices_fit (B : Finset V) (hp : ∀ t v, Bits (p.height t v) d)
    (ha : TariffBits a h) :
    Ordered.PricesFit (Sparse.edge p B) a (edgeBits (Fintype.card V) d + h) :=
  ⟨fun i j => (edge_bits B hp i j).mono (Nat.le_add_right _ _),
    fun i v g => (ha.enter i v g).mono (Nat.le_add_left _ _),
    fun i v g => (ha.leave i v g).mono (Nat.le_add_left _ _),
    fun i g => (ha.center i g).mono (Nat.le_add_left _ _)⟩

variable (vs : List V) (full : ∀ i, i ∈ vs) (D : Ledger x T σ τ) (B : Finset V)

def width (v m k d h : ℕ) := Ordered.width m k (edgeBits v d + h)

theorem circuit_bits (hx : ∀ e, x e ≤ (m : ℚ)) (hs : σ ≤ (k : ℚ))
    (hp : ∀ t v, Bits (p.height t v) d) (ha : TariffBits a h) :
    Flow.Bits (circuit vs full D p B a) (width (Fintype.card V) m k d h) := by
  rw [circuit_sparse]
  exact Ordered.program_bits _ hx hs (prices_fit B hp ha)

def matrix (p : Point V) (a : Fin n → Tariff V) :=
  Flow.instanceOf (circuit vs full D p B a) (Ordered.index vs full D)

def inputBound (v m k d h : ℕ) :=
  Ordered.inputBound v m k (edgeBits v d + h)

theorem input_length (hn : n ≤ Fintype.card V) (hx : ∀ e, x e ≤ (m : ℚ)) (hs : σ ≤ (k : ℚ))
    (hp : ∀ t v, Bits (p.height t v) d) (ha : TariffBits a h) :
    (encCostFlowInstance (matrix vs full D B p a)).length ≤
      inputBound (Fintype.card V) m k d h := by
  rw [matrix,circuit_sparse]
  exact Ordered.compile_length vs full D hn hx hs (prices_fit B hp ha)

end ATSP.Runtime.Compile
