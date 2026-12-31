/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerStripPlan
public import ATSP.Runtime.EulerRecordSpec
public import ATSP.Runtime.CompileEncode
public import ATSP.Runtime.OrderedTour

/-! # The finite data consumed by the ordered ledger compiler -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.EulerCircuit
open ATSP.Machine Pricing Reach Scaled Deletion Prices.Compact

structure Task where
  n : ℕ
  m : ℕ
  L : List (Fin n)
  full : ∀ i, i ∈ L
  x : Amount (Fin n)
  p : Point (Fin n)
  B : Finset (Fin n)
  f : Fin m → Node x (prices p B)
  σ : ℚ
  τ : ℚ
  D : Scaled.Ledger x (fun i => (f i).zone) σ τ
  a : Fin m → Tariff (Fin n)
  bound : ∀ e, x e ≤ (Capacity.cap (Fintype.card (Fin n)) : ℚ)
  scale : σ ≤ 3

namespace Task
variable (z : Task)

abbrev net := ordered z.L z.full z.D
abbrev E := z.net.E
abbrev G := Key (Fin z.n) z.m
abbrev A := Placement.Arc z.net
abbrev C := z.net.program (Sparse.edge z.p z.B) z.a

def site (i : Fin z.m) :=
  (Flat.vector (z.D.φ i),GateTape.rates (z.a i),GateTape.plan (z.D.p i))

def node (i : Fin z.m) : EulerRecord.Plan :=
  (pack (vertex z.n) (z.f i).zone,(z.f i).i.val,(z.f i).j.val,(z.f i).l.map Fin.val)

def data :=
  (EulerRecord.context z.L z.x z.p z.B,(z.m,z.σ),
    (List.finRange z.m).map z.site,(List.finRange z.m).map z.node)

end Task

abbrev Readable {Ω : Type} {R : Type} [Code R] (e : Ω → R) (z : Ω → Task) :=
  Runs e (fun t => (z t).data)

namespace Readable
variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task}
    {i : ∀ t, Fin (z t).m}

theorem order (h : Readable e z) : HasOrder e (fun t => (z t).L) := h.fst.fst.snd
theorem graph (h : Readable e z) : HasGraph e (fun t => (z t).x) :=
  h.fst.fst.fst.pair h.fst.snd.fst
theorem prices (h : Readable e z) : Runs e (fun t => ledger (z t).p (z t).B) :=
  h.fst.snd.snd
theorem count (h : Readable e z) : Runs e (fun t => (z t).m) := h.snd.fst.fst
theorem scale (h : Readable e z) : Runs e (fun t => (z t).σ) := h.snd.fst.snd

theorem site (h : Readable e z) (hi : Runs e (fun t => (i t).val)) :
    Runs e (fun t => (z t).site (i t)) := by
  apply (h.snd.snd.fst.get hi (fun _ => by simp [Task.data])).congr
  intro t
  simp [Task.data]

theorem node (h : Readable e z) (hi : Runs e (fun t => (i t).val)) :
    Runs e (fun t => (z t).node (i t)) := by
  apply (h.snd.snd.snd.get hi (fun _ => by simp [Task.data])).congr
  intro t
  simp [Task.data]

end Readable

end ATSP.Runtime.EulerCircuit
