/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.PairAverage

/-!
# Coupled and independent names in the proof of Lemma 5

The common sample space records all eighteen names. Only the two farthest
choices use the same sample as their reference point. Each distance between
port names uses a fresh draw, including the case of two equal names.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Table

open ATSP.Scale.Ports

/-- The probability space is for choosing analytical endpoints. The graph
vertices and the samples may have different types. -/
structure Names (Ω V : Type*) [Fintype Ω] where
  μ : Ω → ℚ
  law : Probability μ
  draw : Location → Ω → V
  value : V → Profile
  length : V → V → ℚ
  x₀ : V
  y₀ : V

namespace Names

variable {Ω V : Type*} [Fintype Ω] (N : Names Ω V)

def realized (v : Location) (a : Ω) : Profile := N.value (N.draw v a)

def expected (v : Location) : Profile := Profile.mean N.μ (N.realized v)

def point (ξ δ : ℚ) : ℕ → ℚ := assign ξ δ N.expected

theorem point_profile (ξ δ : ℚ) (v : Location) :
    profile (N.point ξ δ) v = N.expected v := assigned ξ δ _ _

def distSaving (v w : V) : ℚ := 1 - N.length v w

def productSaving (i j : Location) : ℚ :=
  avg N.μ fun a => avg N.μ fun b => N.distSaving (N.draw i a) (N.draw j b)

/-- One-point conditional facts for incoming and outgoing lists. -/
structure Distances : Prop where
  nonneg : ∀ i j, 0 ≤ N.length i j
  incoming : ∀ (p : Port) v,
    avg N.μ (fun a => N.distSaving (N.draw p.atVertex a) v) = (N.value v).into p
  outgoing : ∀ (p : Port) v,
    avg N.μ (fun a => N.distSaving v (N.draw p.atVertex a)) = (N.value v).outOf p
  pred : ∀ n a, N.distSaving (N.draw (.before n) a) (N.draw (.centre n) a) =
    (N.realized (.centre n) a).a
  succ : ∀ n a, N.distSaving (N.draw (.centre n) a) (N.draw (.after n) a) =
    (N.realized (.centre n) a).b

variable {N}

theorem Distances.upper (h : N.Distances) (i j : Location) :
    N.productSaving i j ≤ 1 :=
  avg_le N.law fun _ => avg_le N.law fun _ => sub_le_self _ (h.nonneg _ _)

theorem Distances.in_eq (h : N.Distances) (p : Port) (v : Location) :
    N.productSaving p.atVertex v = (N.expected v).into p := by
  unfold productSaving
  rw [avg_comm]
  simp only [h.incoming]
  exact into_avg _ (N.realized v) p

theorem Distances.out_eq (h : N.Distances) (v : Location) (p : Port) :
    N.productSaving v p.atVertex = (N.expected v).outOf p := by
  unfold productSaving
  simp only [h.outgoing]
  exact outOf_avg _ (N.realized v) p

theorem Distances.identity (h : N.Distances) (ξ δ : ℚ) (i j : Port) :
    (j.atVertex.into i).eval (N.point ξ δ) = (i.atVertex.outOf j).eval (N.point ξ δ) := by
  rw [into_eq,outOf_eq,point_profile,point_profile,← h.in_eq,← h.out_eq]

theorem Distances.vz (h : N.Distances) (ξ δ : ℚ) : Vz.eval (N.point ξ δ) ≤ 1 := by
  change (t.outOf .z).eval _ ≤ 1
  rw [outOf_eq,point_profile,← h.out_eq]
  exact h.upper _ _

theorem Distances.vw (h : N.Distances) (ξ δ : ℚ) : Vw.eval (N.point ξ δ) ≤ 1 := by
  change (u.into .w).eval _ ≤ 1
  rw [into_eq,point_profile,← h.in_eq]
  exact h.upper _ _

/-- The main deterministic pair and all other deterministic pairs before
averaging. The latter may be sampled under either joint distribution. -/
structure Pointwise (N : Names Ω V) (s : Scales.Row) (ξ p : ℚ) : Prop where
  start : ∀ a, N.draw x a = N.x₀
  stop : ∀ a, N.draw y a = N.y₀
  main : ∀ r k, scoreAt s (N.point ξ (rate s.l-p)) (N.value N.x₀) (N.value N.y₀) r k p ≤
    p-offset-ξ
  other : ∀ i j r k, scoreAt s (N.point ξ (rate s.l-p)) (N.value i) (N.value j) r k p ≤
    p-offset + K*N.distSaving i j

variable {s : Scales.Row} {ξ p : ℚ}

theorem Pointwise.start_eq (h : N.Pointwise s ξ p) : N.expected x = N.value N.x₀ := by
  change Profile.mean N.μ (fun a => N.value (N.draw x a)) = _
  simp only [h.start,Profile.mean_const N.law]

theorem Pointwise.stop_eq (h : N.Pointwise s ξ p) : N.expected y = N.value N.y₀ := by
  change Profile.mean N.μ (fun a => N.value (N.draw y a)) = _
  simp only [h.stop,Profile.mean_const N.law]

theorem Pointwise.product (h : N.Pointwise s ξ p) (i j : Location) (r : ArmChoice) (k : Code) :
    score s (N.point ξ (rate s.l-p)) i j r k p ≤ p-offset + K*N.productSaving i j := by
  have hc := avg_mono N.law (fun a => avg_mono N.law (fun b =>
    h.other (N.draw i a) (N.draw j b) r k))
  simp only [score_product N.law,avg_add,avg_const N.law,avg_mul] at hc
  rw [score_eq,point_profile,point_profile]
  exact hc

theorem Pointwise.coupled (h : N.Pointwise s ξ p) (i j : Location) (r : ArmChoice) (k : Code) :
    score s (N.point ξ (rate s.l-p)) i j r k p ≤
      p-offset + K*avg N.μ (fun a => N.distSaving (N.draw i a) (N.draw j a)) := by
  have hc := avg_mono N.law (fun a => h.other (N.draw i a) (N.draw j a) r k)
  simp only [score_avg N.law,avg_add,avg_const N.law,avg_mul] at hc
  rw [score_eq,point_profile,point_profile]
  exact hc

private theorem a_eq (z : ℕ → ℚ) (v : Location) :
    v.a.eval z = (profile z v).a := rfl

private theorem b_eq (z : ℕ → ℚ) (v : Location) :
    v.b.eval z = (profile z v).b := rfl

theorem point_xi (N : Names Ω V) (ξ δ : ℚ) : xi.eval (N.point ξ δ) = ξ := rfl

theorem Pointwise.pairs (h : N.Pointwise s ξ p) (hd : N.Distances)
    (hp : offset < p) (hl : p ≤ rate s.l) :
    PairRows s (N.point ξ (rate s.l-p)) p := by
  refine ⟨hp,hl,rfl,hd.vz _ _,hd.vw _ _,?_⟩
  intro ij r k
  cases ij with
  | main =>
    simp only [Pair.arguments,saving,score_eq,point_profile,h.start_eq,h.stop_eq,point_xi,← sub_eq_add_neg]
    exact h.main r k
  | pred n =>
    have hc := h.coupled (.before n) (.centre n) r k
    simp only [hd.pred] at hc
    simp only [Pair.arguments,saving,a_eq,point_profile]
    exact hc
  | succ n =>
    have hc := h.coupled (.centre n) (.after n) r k
    simp only [hd.succ] at hc
    simp only [Pair.arguments,saving,b_eq,point_profile]
    exact hc
  | incoming port v =>
    simp only [Pair.arguments,saving,into_eq,point_profile,← hd.in_eq]
    exact h.product _ _ r k
  | outgoing v port =>
    simp only [Pair.arguments,saving,outOf_eq,point_profile,← hd.out_eq]
    exact h.product _ _ r k

end Names
end ATSP.Certificate.Tour.Table
