/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerGreedy

/-! # Time bounds for the ingredients of all seventeen profile coordinates -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
@[expose] public section
namespace ATSP.Runtime.Decision
open ATSP.Machine ATSP.Certificate.Tour
open ATSP.Certificate.Tour.Table (Labels Geometry Bounds)

variable {Ω Γ : Type} {R A D : Type} [Code R] [Code A] [Code D]
    {I V : Ω → Type} [∀ t, Fintype (I t)]
    {e : Ω → R} {a : ∀ t, I t ↪ A} {b : ∀ t, V t ↪ ℕ}
    {s : Scales.Row} {L : ∀ t, Labels (I t) (V t) s} {G : ∀ t, Geometry (V t)}
    {i : ∀ t, V t} {f g : ∀ t, V t → ℚ} {z : Γ → D} {p : Γ → Ω}

structure HasLabels (e : Ω → R) (a : ∀ t, I t ↪ A) (b : ∀ t, V t ↪ ℕ)
    (L : ∀ t, Labels (I t) (V t) s) : Prop where
  all : HasSet e a (fun _ => Finset.univ)
  loc : Readable e a (fun t j => b t ((L t).loc j))
  up : Readable e a (fun t => (L t).up)
  lo : Readable e a (fun t => (L t).lo)

structure HasGeometry (e : Ω → R) (b : ∀ t, V t ↪ ℕ)
    (G : ∀ t, Geometry (V t)) : Prop where
  inMax : Readable e b (fun t => (G t).inMax)
  outMax : Readable e b (fun t => (G t).outMax)
  length : ∀ {Γ D : Type} [Code D] {z : Γ → D} (p : Γ → Ω) (i j : ∀ t, V (p t)),
    Runs z (fun t => e (p t)) → Runs z (fun t => b (p t) (i t)) →
      Runs z (fun t => b (p t) (j t)) → Runs z (fun t => (G (p t)).length (i t) (j t))

namespace HasGeometry

theorem base (h : HasGeometry e b G) (hz : Runs z (fun t => e (p t))) :
    HasGeometry z (fun t => b (p t)) (fun t => G (p t)) := by
  refine ⟨h.inMax.base hz,h.outMax.base hz,?_⟩
  intro Δ C inst r q i j hr hi hj
  exact h.length (p ∘ q) i j (hz.base hr) hi hj

theorem r (h : HasGeometry e b G) (hi : Runs e (fun t => b t (i t))) :
    Readable e b (fun t => (G t).r (i t)) := by
  constructor
  intro Δ C inst r q j hr hj
  exact ((h.inMax.get i hi).base hr).sub
    (h.length q j (fun t => i (q t)) hr hj (hi.base hr))

theorem t (h : HasGeometry e b G) (hi : Runs e (fun t => b t (i t))) :
    Readable e b (fun t => (G t).t (i t)) := by
  constructor
  intro Δ C inst r q j hr hj
  exact ((h.outMax.get i hi).base hr).sub
    (h.length q (fun t => i (q t)) j hr (hi.base hr) hj)

end HasGeometry

namespace HasLabels

theorem base (h : HasLabels e a b L) (hz : Runs z (fun t => e (p t))) :
    HasLabels z (fun t => a (p t)) (fun t => b (p t)) (fun t => L (p t)) :=
  ⟨h.all.base hz,h.loc.base hz,h.up.base hz,h.lo.base hz⟩

theorem arm (h : HasLabels e a b L) (hf : Readable e b f) :
    Readable e a (fun t => (L t).arm (f t)) := by
  constructor
  intro Δ C inst r q j hr hj
  exact hf.run q (fun t => (L (q t)).loc (j t)) hr (h.loc.run q j hr hj)

variable [∀ t, DecidableEq (I t)]

theorem lower (h : HasLabels e a b L) :
    Readable e a (fun t => (L t).lower) := by
  constructor
  intro Δ C inst r q j hr hj
  exact (h.lo.run q j hr hj).div ((h.lo.sum h.all).base hr)

theorem low (h : HasLabels e a b L) (hf : Readable e b f) :
    Runs e (fun t => (L t).lowGain (f t)) :=
  h.lower.gain (h.arm hf) h.all

theorem high (h : HasLabels e a b L) (hf : Readable e b f) (hg : Readable e b g) :
    Runs e (fun t => (L t).highGain (f t)
      (Greedy.select (L t).up ((L t).arm (g t)) (1/2))) :=
  (Runs.const 2).mul ((h.arm hf).gain
    (Greedy.select_time h.all h.up (h.arm hg) (.const (1/2))) h.all)

theorem whole (h : HasLabels e a b L) (hf : Readable e b f) :
    Runs e (fun t => Scale.Ports.gain ((L t).arm (f t))
      (Greedy.select (L t).total ((L t).arm (f t)) 1)) :=
  (h.arm hf).gain (Greedy.select_time h.all (h.up.add h.lo) (h.arm hf) (.const 1)) h.all

theorem reduced (h : HasLabels e a b L) (hf : Readable e b f) :
    Runs e (fun t => (L t).lowGain (f t) *
      (1 - Greedy.threshold (L t).up ((L t).arm (f t)) (1/2))) :=
  (h.low hf).mul ((Runs.const 1).sub
    (Greedy.threshold_time h.all h.up (h.arm hf) (.const (1/2))))

end HasLabels
end ATSP.Runtime.Decision
