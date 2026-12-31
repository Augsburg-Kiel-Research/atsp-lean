/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Optimize
public import ATSP.Runtime.PriceSolve
public import ATSP.Runtime.TariffLPBits

/-! # Computing the secondary compact prices

The input vector is the actual result of the initial solve. The tariff
problem maximizes the negative of the compact fee. The finite pool of
level sets contains every nonzero price returned by the decoder.
-/

set_option synthInstance.maxSize 1024

@[expose] public section
namespace ATSP.Runtime.Optimize
open Finset Matrix
open ATSP.Runtime.Compact (Bits)
open ATSP.Prices.Compact

variable {V : Type} [DecidableEq V] [Fintype V] [BoxLP.Order V] {B : Finset V}
    {b : V → ℚ} {a x : Amount V} {c : DirectedMetric V}
    {z : ATSP.Runtime.Compact.Col V → ℚ} {k l m : ℕ} {S : Solver}

def tariffLength (n l k m : ℕ) := l + TariffLP.rhsLength n k m + n

def tariff (S : Solver) (B : Finset V) (b : V → ℚ) (a x : Amount V) (l k m : ℕ) :
    Option (TariffLP.Col V → ℚ) :=
  maximum S (TariffLP.matrix B b x) (TariffLP.rhs a x) (TariffLP.objective V)
    (tariffLength (Fintype.card V) l k m)

theorem tariff_spec (hS : Correct S) (hb : ∀ i, Bits (b i) l)
    (ha : ∀ e, Bits (a e) k) (hx : ∀ e, Bits (x e) m)
    (hs : ∃ w, TariffLP.Maximum B b a x w) :
    ∃ w, tariff S B b a x l k m = some w ∧ TariffLP.Maximum B b a x w := by
  let K := tariffLength (Fintype.card V) l k m
  have hm (r j) : Bits (TariffLP.matrix B b x r j) K :=
    (TariffLP.matrix_bits B hb x r j).mono (by unfold K tariffLength; omega)
  have hr (r) : Bits (TariffLP.rhs a x r) K :=
    (TariffLP.rhs_bits ha hx r).mono (by unfold K tariffLength; omega)
  have hc (j) : Bits (TariffLP.objective V j) K :=
    (TariffLP.objective_bits j).mono (by unfold K tariffLength; omega)
  exact maximum_of_optimal hS hm hr hc hs

theorem tariff_prices (hS : Correct S) (hb : ∀ i, Bits (b i) l)
    (hc : ∀ i j, Bits (c.cost i j) k) (hm : ∀ e, Bits (ATSP.Runtime.Compact.project z e) m)
    (hz : ATSP.Runtime.Compact.Optimal (ATSP.Runtime.Compact.initial B b) c z) :
    let x := ATSP.Runtime.Compact.project z
    ∃ w, tariff S B b (Prices.arcCost c) x l k m = some w ∧
      TariffLP.Maximum B b (Prices.arcCost c) x w ∧
      let p := TariffLP.unpack w
      Prices.System b (Prices.arcCost c) x (prices p B) p.π ∧
      (pool p).card ≤ Fintype.card V ^ 2 ∧
      ∀ D : Prices.Shore B, prices p B D ≠ 0 → D.val ∈ pool p := by
  obtain ⟨h,read⟩ := after_initial hz
  obtain ⟨w,he,hw⟩ := tariff_spec (a := Prices.arcCost c) hS hb (fun _ => hc _ _) hm h
  exact ⟨w,he,hw,read _ hw⟩

/-- Read a common width directly from the entries of a rational table. -/
def width {I : Type} [Fintype I] (v : I → ℚ) :=
  univ.sup (fun i => max (v i).num.natAbs.size (v i).den.size)

theorem width_bits {I : Type} [Fintype I] (v : I → ℚ) (i : I) :
    Bits (v i) (width v) := by
  have h : max (v i).num.natAbs.size (v i).den.size ≤ width v :=
    le_sup (f := fun i => max (v i).num.natAbs.size (v i).den.size) (mem_univ i)
  exact ⟨(Nat.size_le.mp (max_le_iff.mp h).1).le,(Nat.size_le.mp (max_le_iff.mp h).2).le⟩

theorem width_bound {I : Type} [Fintype I] {v : I → ℚ} (hv : ∀ i, Bits (v i) k) :
    width v ≤ k+1 := by
  have h : (2:ℕ)^k < 2^(k+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  exact Finset.sup_le fun i _ => max_le (Nat.size_le.mpr ((hv i).1.trans_lt h))
    (Nat.size_le.mpr ((hv i).2.trans_lt h))

def pricePoint (S : Solver) (B : Finset V) (b : V → ℚ) (a x : Amount V) : Option (Point V) :=
  (tariff S B b a x (width b) (width a) (width x)).map TariffLP.unpack

theorem pricePoint_spec (hS : Correct S)
    (hz : ATSP.Runtime.Compact.Optimal (ATSP.Runtime.Compact.initial B b) c z) :
    let x := ATSP.Runtime.Compact.project z
    ∃ p, pricePoint S B b (Prices.arcCost c) x = some p ∧
      Prices.System b (Prices.arcCost c) x (prices p B) p.π ∧
      (pool p).card ≤ Fintype.card V ^ 2 ∧
      ∀ D : Prices.Shore B, prices p B D ≠ 0 → D.val ∈ pool p := by
  obtain ⟨w,he,_,hs⟩ := tariff_prices hS (width_bits b)
    (fun i j => width_bits (Prices.arcCost c) (i,j))
    (width_bits (ATSP.Runtime.Compact.project z)) hz
  exact ⟨TariffLP.unpack w,by rw [pricePoint,he]; rfl,hs⟩

end ATSP.Runtime.Optimize
