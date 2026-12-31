/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoxSize
public import ATSP.Runtime.BoundDecoded
public import ATSP.Runtime.Initial
import Mathlib.Tactic.GCongr

/-! # Widths in the two successive initial LP computations

The actual capped solution is passed to the tariff program. The
widths here depend only on the number of vertices and the input cost
width, including the measured widths used by the calls themselves.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime
open Compact
open ATSP.Prices.Compact

variable {V : Type} [DecidableEq V] [Fintype V] [BoxLP.Order V] {B : Finset V}
    {b : V → ℚ} {a x : Amount V} {c : DirectedMetric V}
    {z : ATSP.Runtime.Compact.Col V → ℚ} {k l m : ℕ}

namespace BoxLP

def cappedLength (n k : ℕ) := maximumLength (Bound.Capped.rows n)
  (Bound.Capped.columns n) (Bound.Capped.width n k)

theorem capped_common (E : Enumeration) (hb : ∀ i, Bits (b i) 0)
    (hc : ∀ i j, Bits (c.cost i j) k)
    (hz : Bound.Capped.solve (solver E) B b c k = some z) :
    Bound.Common z (cappedLength (Fintype.card V) k) := by
  obtain ⟨hm,hr,ho⟩ := Bound.Capped.bits (c := c) B hb hc
  unfold Bound.Capped.solve at hz
  have hh := maximum_common E hm hr ho hz
  rw [(Bound.Capped.size V).1,(Bound.Capped.size V).2] at hh
  exact hh

def tariffLength (n l k m : ℕ) := maximumLength (2*n^3+4*n^2+1)
  (n^3+n^2+n) (Optimize.tariffLength n l k m)

theorem tariff_common (E : Enumeration) (hb : ∀ i, Bits (b i) l)
    (ha : ∀ e, Bits (a e) k) (hx : ∀ e, Bits (x e) m) {w : TariffLP.Col V → ℚ}
    (hw : Optimize.tariff (solver E) B b a x l k m = some w) :
    Bound.Common w (tariffLength (Fintype.card V) l k m) := by
  let K := Optimize.tariffLength (Fintype.card V) l k m
  have hm (r j) : Bits (TariffLP.matrix B b x r j) K :=
    (TariffLP.matrix_bits B hb x r j).mono (by unfold K Optimize.tariffLength; omega)
  have hr (r) : Bits (TariffLP.rhs a x r) K :=
    (TariffLP.rhs_bits ha hx r).mono (by unfold K Optimize.tariffLength; omega)
  have ho (j) : Bits (TariffLP.objective V j) K :=
    (TariffLP.objective_bits j).mono (by unfold K Optimize.tariffLength; omega)
  have hh := maximum_common E hm hr ho hw
  rw [(TariffLP.size V).1,(TariffLP.size V).2] at hh
  exact hh

def pointLength (n l k m : ℕ) := tariffLength n (l+1) (k+1) (m+1)

theorem pricePoint_common (E : Enumeration) (hb : ∀ i, Bits (b i) l)
    (ha : ∀ e, Bits (a e) k) (hx : ∀ e, Bits (x e) m) {p : Point V}
    (hp : Optimize.pricePoint (solver E) B b a x = some p) :
    Bound.Common (TariffLP.encode p) (pointLength (Fintype.card V) l k m) := by
  unfold Optimize.pricePoint at hp
  obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hp
  rw [TariffLP.encode_unpack]
  have hh := tariff_common E (Optimize.width_bits b) (Optimize.width_bits a)
    (Optimize.width_bits x) hw
  have hl := Optimize.width_bound hb
  have hk := Optimize.width_bound ha
  have hm := Optimize.width_bound hx
  refine hh.mono (outputLength_mono ?_)
  unfold Optimize.tariffLength TariffLP.rhsLength
  gcongr

end BoxLP

namespace Initial

def primalLength (n k : ℕ) := BoxLP.cappedLength n (k+1)
def priceLength (n k : ℕ) := BoxLP.pointLength n 0 k (primalLength n k)

theorem primal_common (E : BoxLP.Enumeration) (hb : ∀ i, Bits (b i) 0)
    (hc : ∀ i j, Bits (c.cost i j) k) (hz : primal E B b c = some z) :
    Bound.Common z (primalLength (Fintype.card V) k) := by
  have hh := BoxLP.capped_common (c := c) E hb
    (fun i j => Optimize.width_bits (Prices.arcCost c) (i,j)) hz
  have hk := Optimize.width_bound (v := Prices.arcCost c) (k := k) (fun _ => hc _ _)
  exact hh.mono (BoxLP.outputLength_mono (Nat.add_le_add_left hk _))

/-- The actual primal entries share a bounded denominator. So do all
entries of the encoded prices, including potentials and crosses. -/
theorem run_common (E : BoxLP.Enumeration) (hb : ∀ i, Bits (b i) 0)
    (hc : ∀ i j, Bits (c.cost i j) k) {u : Output V} (hu : run E B b c = some u) :
    Bound.Common u.1 (primalLength (Fintype.card V) k) ∧
    Bound.Common (TariffLP.encode u.2) (priceLength (Fintype.card V) k) := by
  cases hz : primal E B b c with
  | none => simp [run,hz] at hu
  | some z =>
    cases hp : Optimize.pricePoint (BoxLP.solver E) B b (Prices.arcCost c) (project z) with
    | none => simp [run,hz,hp] at hu
    | some p =>
      have he : (project z,p) = u := by simpa [run,hz,hp] using hu
      subst u
      have hx := (primal_common E hb hc hz).pullback Compact.arc
      exact ⟨hx,BoxLP.pricePoint_common (a := Prices.arcCost c) E hb
        (fun _ => hc _ _) hx.bits hp⟩

theorem run_bits (E : BoxLP.Enumeration) (hb : ∀ i, Bits (b i) 0)
    (hc : ∀ i j, Bits (c.cost i j) k) {u : Output V} (hu : run E B b c = some u) :
    let n := Fintype.card V
    let d := priceLength n k
    (∀ e, Bits (u.1 e) (primalLength n k)) ∧ (∀ t v, Bits (u.2.height t v) d) ∧
    (∀ t e, Bits (u.2.cross t e) d) ∧ (∀ v, Bits (u.2.π v) d) ∧
    (∀ S, Bits (prices u.2 B S) (Bound.decodedLength n d)) := by
  obtain ⟨hx,hp⟩ := run_common E hb hc hu
  have hh (t v) : Bits (u.2.height t v) (priceLength (Fintype.card V) k) :=
    hp.bits (TariffLP.height t v)
  exact ⟨hx.bits,hh,fun t e => hp.bits (TariffLP.cross t e),
    fun v => hp.bits (TariffLP.potential v),Bound.price_bits hh⟩

open Turing.MultiTapeTM

def outputLength (n k : ℕ) :=
  2 * BoxLP.vectorLength (n^2) (primalLength n k) + 1 +
    BoxLP.vectorLength (n^3+n^2+n) (priceLength n k)

/-- Binary length of the returned arc vector and the entire compact
price table, encoded in the same orders used by the oracle. -/
theorem run_output_size (E : BoxLP.Enumeration) (hb : ∀ i, Bits (b i) 0)
    (hc : ∀ i j, Bits (c.cost i j) k) {u : Output V} (hu : run E B b c = some u) :
    (encProd (encList encRat) (encList encRat)
      ((E.order (V × V)).items.map u.1,(E.order (TariffLP.Col V)).items.map (TariffLP.encode u.2))).length
      ≤ outputLength (Fintype.card V) k := by
  obtain ⟨hx,hp⟩ := run_common E hb hc hu
  have hi := BoxLP.vector_size (E.order (V × V)) hx
  have hj := BoxLP.vector_size (E.order (TariffLP.Col V)) hp
  rw [Fintype.card_prod,← pow_two] at hi
  rw [(TariffLP.size V).2] at hj
  rw [length_encProd]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hi) 1) hj

end Initial
end ATSP.Runtime
