/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompileMass
public import ATSP.Runtime.CompileSolve

/-! # Storing the ordered compiler's rows as natural numbers

The two numberings used in the file format combine to exactly the
subdivision numbering used by the circulation solver. The table stores
signed tolls and fractional witness entries along with the endpoints
and integer intervals.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.Compile
open Scaled Network Placement Prices.Compact Cslib.Encoding
open ATSP.Runtime.Compact (Bits)

universe u
variable {V : Type u} [DecidableEq V] {n k h d m r s t : ℕ} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ} {p : Point V} {a : Fin n → Tariff V}

section
variable [Fintype V] (vs : List V) (full : ∀ i, i ∈ vs) (D : Ledger x T σ τ)

def baseIndex :=
  Ordered.number vs.dedup (List.nodup_dedup _) (fun i => List.mem_dedup.mpr (full i))

def packetIndex :=
  let v := baseIndex vs full
  let c := Ordered.number (Ordered.cuts vs full D) (Ordered.cuts_nodup vs full D)
    (Ordered.cuts_full vs full D)
  Ordered.joint (Ordered.joint v v) c

def keyIndex (n : ℕ) :=
  Ordered.joint (Equiv.refl (Fin n))
    (Ordered.number (Strips.order vs) (Strips.order_nodup vs) (Strips.order_full full))

def vertexIndex :=
  let b := Ordered.number [false,true] (by decide) (by intro i; cases i <;> simp)
  let q := Ordered.joint (packetIndex vs full D) (Equiv.refl (Fin (n+n)))
  Ordered.either (Ordered.either (baseIndex vs full) q) (Ordered.joint (keyIndex vs full n) b)

def arcIndex :=
  let q := Ordered.joint (packetIndex vs full D) (Equiv.refl (Fin (n+n+1)))
  Ordered.either q (keyIndex vs full n)

theorem index_eq :
    Flow.numbering (vertexIndex vs full D) (arcIndex vs full D) = Ordered.index vs full D := rfl

end

namespace Input
variable {vs : List V} {full : ∀ i, i ∈ vs}
    (I : Input vs full x T σ τ) (B : Finset V)

def words (p : Point V) (a : Fin n → Tariff V) :=
  letI := vertices vs full
  Flow.sourceWords (I.build p B a) (vertexIndex vs full I.ledger) (arcIndex vs full I.ledger)

theorem storage_bound (hn : n ≤ vs.dedup.length)
    (hx : ∀ e, x e ≤ (m : ℚ)) (hs : σ ≤ (k : ℚ))
    (hp : ∀ z v, Bits (p.height z v) d) (ha : TariffBits a h)
    (hd : letI := vertices vs full; PlanBits I.ledger r s t) :
    (encList encNat (I.words B p a)).length ≤ storage vs.dedup.length m k d h r s t := by
  let := vertices vs full
  have he : vs.dedup.length = Fintype.card V :=
    Strips.count (fun i => List.mem_dedup.mpr (full i)) (List.nodup_dedup vs)
  rw [he] at hn ⊢
  exact Compile.storage_bound vs full I.ledger B (vertexIndex vs full I.ledger)
    (arcIndex vs full I.ledger) hn hx hs hp ha hd

theorem numbering :
    letI := vertices vs full
    I.compiled p B a =
      Flow.instanceOf (I.build p B a)
        (Flow.numbering (vertexIndex vs full I.ledger) (arcIndex vs full I.ledger)) := by
  let := vertices vs full
  exact I.compiled_eq p B a

end Input
end ATSP.Runtime.Compile
