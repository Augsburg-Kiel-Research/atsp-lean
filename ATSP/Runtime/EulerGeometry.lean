/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerCertify
public import ATSP.Runtime.EulerModel

/-! # Constructing and checking the local geometry on a block -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
@[expose] public section
namespace ATSP.Runtime.Decision
open ATSP.Machine Pricing Reach Prices.Compact ATSP.Certificate.Tour

variable {Ω Γ : Type} {R D : Type} [Code R] [Code D]
    {V : Ω → Type} {e : Ω → R} {b : ∀ t, V t ↪ ℕ}
    {d : ∀ t, V t → V t → ℚ} {v : ∀ t, V t} {vs : ∀ t, List (V t)}
    {z : Γ → D} {p : Γ → Ω}

structure Distances (e : Ω → R) (b : ∀ t, V t ↪ ℕ)
    (d : ∀ t, V t → V t → ℚ) : Prop where
  run : ∀ {Γ D : Type} [Code D] {z : Γ → D} (p : Γ → Ω) (i j : ∀ t, V (p t)),
    Runs z (fun t => e (p t)) → Runs z (fun t => b (p t) (i t)) →
      Runs z (fun t => b (p t) (j t)) → Runs z (fun t => d (p t) (i t) (j t))

namespace Distances

theorem base (h : Distances e b d) (hz : Runs z (fun t => e (p t))) :
    Distances z (fun t => b (p t)) (fun t => d (p t)) := by
  constructor
  intro Δ C inst r q i j hr hi hj
  exact h.run (p ∘ q) i j (hz.base hr) hi hj

theorem valid [∀ t, Fintype (V t)] (h : Distances e b d)
    (ho : Scan e vs (fun t => b t)) (full : ∀ t i, i ∈ vs t) :
    Runs e (fun t => decide (∀ i j, 0 ≤ d t i j ∧ d t i j ≤ 1)) := by
  let ys := fun u => (vs u).product (vs u)
  let a := fun u (q : V u × V u) => (b u q.1,b u q.2)
  have i := Runs.item ys e a
  have k := h.run (z := read ys e a) Cursor.w (fun u => u.item.1) (fun u => u.item.2)
    (Runs.input _).fst i.fst i.snd
  apply ((ho.product ho).all (fun u q => decide (0 ≤ d u q.1 q.2 ∧ d u q.1 q.2 ≤ 1))
    (((Runs.const 0).le k).conj (k.le (.const 1)))).congr
  intro u
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun g i j => of_decide_eq_true (g (i,j) (List.mem_product.mpr ⟨full _ i,full _ j⟩)),
    fun g q _ => decide_eq_true (g q.1 q.2)⟩

private theorem max_time {f : ∀ t, V t → ℚ} (ho : Scan e vs (fun t => b t))
    (hf : Readable e b f) (hv : Runs e (fun t => b t (v t))) :
    Runs e (fun t => f t (far (vs t) (f t) (v t))) := by
  have k := hf.run (z := read vs e (fun t => b t)) Cursor.w (fun q => q.item)
    (Runs.input _).fst (Runs.item _ _ _)
  have y := ho.maxRecord (fun t i => - -f t i) k.neg.neg
  refine hf.get _ ((y.getD hv).congr ?_)
  intro t
  rw [EulerPaths.minimum,far]
  cases Paths.choose (fun i => -f t i) (vs t) <;> rfl

theorem geometry_time (h : Distances e b d) (ho : Scan e vs (fun t => b t))
    (full : ∀ t i, i ∈ vs t) (hd : ∀ t i j, 0 ≤ d t i j ∧ d t i j ≤ 1) :
    HasGeometry e b (fun t => geometry (vs t) (full t) (d t) (hd t)) := by
  refine ⟨⟨?_⟩,⟨?_⟩,h.run⟩
  · intro Δ C inst r q i hr hi
    refine max_time (e := r) (vs := fun t => vs (q t)) (b := fun t => b (q t))
      (v := i) (f := fun t j => d (q t) j (i t)) (ho.base hr) ⟨?_⟩ hi
    intro Ξ H iH u g j hu hj
    exact h.run (q ∘ g) j (fun t => i (g t)) (hr.base hu) hj (hi.base hu)
  · intro Δ C inst r q i hr hi
    refine max_time (e := r) (vs := fun t => vs (q t)) (b := fun t => b (q t))
      (v := i) (f := fun t j => d (q t) (i t) j) (ho.base hr) ⟨?_⟩ hi
    intro Ξ H iH u g j hu hj
    exact h.run (q ∘ g) (fun t => i (g t)) j (hr.base hu) (hi.base hu) hj

end Distances

variable {n : Ω → ℕ} {L : ∀ t, List (Fin (n t))} {x : ∀ t, Amount (Fin (n t))}
    {T B : ∀ t, Finset (Fin (n t))} {y : ∀ t, Point (Fin (n t))} {c : Ω → ℚ}

theorem normalized_time (hl : HasOrder e L) (hx : HasGraph e x) (ht : HasVertices e T)
    (hb : Runs e (fun t => ledger (y t) (B t))) (hc : Runs e c) :
    Distances e (fun t => regionKey (T t))
      (fun t => normalized (L t) (x t) (T t) (Sparse.edge (y t) (B t)) (c t)) := by
  constructor
  intro Δ C inst r q i j hr hi hj
  exact (EulerPaths.dist_time (e := r) (L := fun t => L (q t)) (x := fun t => x (q t))
    (D := fun t => T (q t)) (p := fun t => y (q t)) (B := fun t => B (q t))
    (s := fun t => (i t).val) (t := fun t => (j t).val)
    (hl.base hr) (hx.base hr) (ht.base hr) (hb.base hr) hi hj).div (hc.base hr)

end ATSP.Runtime.Decision
