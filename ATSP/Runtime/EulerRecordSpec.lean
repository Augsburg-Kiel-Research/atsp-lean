/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerRecordTime
public import ATSP.Runtime.EulerDecode
public import ATSP.Runtime.EulerActive

/-!
# Polynomial realization of the tour after rounding

The input consists of the ledger's wire and gate records, the original
primal vector, the sparse prices and the seed. The proof compares the
entire vertex sequence to the deterministic tour of the compiled ledger.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1500000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.EulerRecord
open EulerPaths EulerStack ATSP.Machine Scaled Deletion Network Placement
open Pricing (vertex)
open Prices.Compact (Point prices)

variable {J : Type} {n m b : ℕ} {x : Amount (Fin n)} {B : Finset (Fin n)}
    {p : Point (Fin n)} {σ τ : ℚ} {f : Fin m → Node x (prices p B)}
    {D : Ledger x (fun i => (f i).zone) σ τ}
    {a : Fin m → Tariff (Fin n)} {es : List D.E} {ks : List (Key (Fin n) m)}
    {C : Circuit (Vertex D) (Arc D)} {z : Arc D → ℚ}

def records (key : Key (Fin n) m ↪ J) (vs : List (Fin n)) (r u : Fin n)
    (l : List (Fin n)) (es : List D.E) (ks : List (Key (Fin n) m))
    (C : Circuit (Vertex D) (Arc D)) (a : Fin m → Tariff (Fin n)) (z : Arc D → ℚ) :
    Data J :=
  (context vs x p B,(r.val,u.val,l.map (vertex n)),es.map (wire key C z),
    ks.map (gate key f a (z ∘ Sum.inr)))

private theorem active (hc : C = D.program (ATSP.Path.toll (prices p B)) a)
    (loc : D.Placement z) (i : Arc D) (hi : z i ≠ 0) :
    Sum.elim (left D) loc.start i = site loc (C.edge i).1 := by
  subst C
  cases i with
  | inl e => exact (Rendering.left (p := loc) hi).symm
  | inr k => rfl

variable [DecidableEq J]

theorem assemble_eq (key : Key (Fin n) m ↪ J)
    (hc : C = D.program (ATSP.Path.toll (prices p B)) a)
    (hz : C.Rounding z) (full : ∀ i, i ∈ es) (ks : List (Key (Fin n) m))
    (vs : List (Fin n)) (r u : Fin n) (l : List (Fin n)) :
    let loc := place hc hz r full
    let recs := records key vs r u l es ks C a z
    assemble recs.1 recs.2.1 recs.2.2.1 recs.2.2.2 =
      encode (vertex n) vs r r u l (ids es ks) z (Sum.elim (left D) loc.start)
        (walks D (Expand.gateWalk vs (Sparse.edge p B) loc a)) := by
  let loc := place hc hz r full
  let gates := Expand.gateWalk vs (Sparse.edge p B) loc a
  have g := gate_eq key hc hz r full vs
  simp only [List.map_map,Function.comp_def] at g
  dsimp only
  simp only [assemble,records,encode,rows,ids,List.map_append,List.map_map,Function.comp_def]
  apply congrArg (fun rows => (vs.map (vertex n),r.val,r.val,u.val,l.map (vertex n),rows))
  exact congrArg₂ List.append
    (congrArg (fun h => es.map h) (funext (plain_eq key C z gates)))
    (congrArg (fun h => ks.map h) (funext g))

theorem finish_eq (key : Key (Fin n) m ↪ J)
    (hc : C = D.program (ATSP.Path.toll (prices p B)) a)
    (idx : Vertex D ⊕ Arc D ≃ Fin b) (full : ∀ i, i ∈ es)
    (he : es.Nodup) (hk : ks.Nodup) (cover : ∀ k, k ∈ ks)
    {vs : List (Fin n)} (hv : ∀ i, i ∈ vs) (r u : Fin n) (l : List (Fin n))
    (hx : ∀ e, x e ≤ (Capacity.cap (Fintype.card (Fin n)) : ℚ)) (hσ : σ ≤ 3) :
    finish (records key vs r u l es ks C a (solution C idx full)) =
      (Placement.tour hc idx full vs (Sparse.edge p B) r u l).map Fin.val := by
  have hz := (solution_spec (C := C) idx full).rounded
  unfold finish
  rw [assemble_eq key hc hz full ks vs r u l]
  refine Eq.trans ?_ (EulerStack.tour_eq (vertex n) hc idx full hv
    (ids_nodup he hk) (ids_full full cover) (Sparse.edge p B) r u l hx hσ)
  exact replace_source _ _ _ _ _ _ _ _ _ _ _ (active hc (place hc hz r full))

end ATSP.Runtime.EulerRecord
