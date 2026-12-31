/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeMedian

/-! # Exact evaluation of the local trial optimization in either orientation -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Finset

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R}
    {I J : Ω → Type} {L : ∀ u, List (I u)} {U : ∀ u, List (J u)}
    {a : ∀ u, I u → Port} {b : ∀ u, J u → ℕ}
    {loc : ∀ u, I u → J u} {q l : ∀ u, I u → ℚ} {K G : Ω → ℚ}
    {d : ∀ u, DirectedMetric (J u)} {h : ∀ u, J u → ℚ}

structure Scores (e : Ω → R) {I J : Ω → Type} (L : ∀ u, List (I u)) (U : ∀ u, List (J u))
    (a : ∀ u, I u → Port) (b : ∀ u, J u → ℕ)
    (loc : ∀ u, I u → J u) (q : ∀ u, I u → ℚ) (d : ∀ u, DirectedMetric (J u))
    (l : ∀ u, I u → ℚ) (h : ∀ u, J u → ℚ) (K G : Ω → ℚ) : Prop where
  ports : Scan e L a
  places : Scan e U b
  inj : ∀ u, Function.Injective (a u)
  site : ∀ u i, b u (loc u i) = (a u i).1
  mass : Query e a q
  cost : Query e (fun u => Prod.map (b u) (b u)) (fun u i => (d u).cost i.1 i.2)
  context : Query e a l
  half : Query e b h
  scale : Runs e K
  offset : Runs e G

namespace Scores

variable (z : Scores e L U a b loc q d l h K G)
include z

theorem base {Γ S : Type} [Code S] {g : Γ → S} (p : Γ → Ω) (he : Runs g (fun y => e (p y))) :
    Scores g (fun y => L (p y)) (fun y => U (p y)) (fun y => a (p y)) (fun y => b (p y))
      (fun y => loc (p y)) (fun y => q (p y)) (fun y => d (p y)) (fun y => l (p y))
      (fun y => h (p y)) (fun y => K (p y)) (fun y => G (p y)) := by
  exact ⟨z.ports.base (p := p) he,z.places.base (p := p) he,fun y => z.inj (p y),
    fun y => z.site (p y),z.mass.base p he,z.cost.base p he,z.context.base p he,
    z.half.base p he,z.scale.base (p := p) he,z.offset.base (p := p) he⟩

include z

theorem shift {i : ∀ u, I u} (hi : Runs e (fun u => a u (i u))) :
    Query e a (fun u j => (d u).cost (loc u j) (loc u (i u)) + l u j) := by
  constructor
  intro Γ S _ g p j hg hj
  refine (z.cost.run p (fun y => (loc (p y) (j y),loc (p y) (i (p y)))) hg ?_).add
    (z.context.run p j hg hj)
  apply (hj.fst.pair (hi.fst.base (p := p) hg)).congr
  intro y
  simp only [Prod.map,z.site]

variable [∀ u, DecidableEq (I u)]

theorem penalty {i : ∀ u, I u} (hi : Runs e (fun u => a u (i u))) :
    Runs e (fun u =>
      let w := fun j => (d u).cost (loc u j) (loc u (i u)) + l u j
      Return.trialCost (L u) (q u) w (Return.median (L u) (q u) w)) :=
  trialCost_time z.ports z.inj z.mass (z.shift hi)
    (median_time z.ports z.inj z.mass (z.shift hi))

theorem value :
    Query e (fun u => Prod.map (a u) (b u)) (fun u t =>
      let w := fun j => (d u).cost (loc u j) (loc u t.1) + l u j
      K u * (d u).cost (loc u t.1) t.2 + (K u + 1) * (h u (loc u t.1) + h u t.2) -
      Return.trialCost (L u) (q u) w (Return.median (L u) (q u) w) - G u) := by
  constructor
  intro Γ S _ g p i hg hi
  have zz := z.base p hg
  have ht := hi.fst.fst.congr (f' := fun y => b (p y) (loc (p y) (i y).1))
    (fun y => (z.site _ _).symm)
  have hc := z.cost.run p (fun y => (loc (p y) (i y).1,(i y).2)) hg (ht.pair hi.snd)
  have hh := (z.half.run p (fun y => loc (p y) (i y).1) hg ht).add
    (z.half.run p (fun y => (i y).2) hg hi.snd)
  exact (((zz.scale.mul hc).add ((zz.scale.add (.const 1)).mul hh)).sub
    (zz.penalty (i := fun y => (i y).1) hi.fst)).sub zz.offset

variable (full : ∀ u i, i ∈ L u) (allJ : ∀ u j, j ∈ U u) (ne : ∀ u, Nonempty (I u))

theorem chosen :
    Runs e (fun u =>
      let t := Return.bestTrial (full u) (allJ u) (ne u) (loc u) (q u) (d u) (l u) (h u) (K u) (G u)
      (a u t.label,b u t.stop)) := by
  have hf : ∀ u (i : I u × J u), i ∈ L u ×ˢ U u :=
    fun u i => List.mem_product.mpr ⟨full u i.1,allJ u i.2⟩
  have hn : ∀ u, Nonempty (I u × J u) := by
    intro u
    obtain ⟨i⟩ := ne u
    exact ⟨i,loc u i⟩
  exact maximize_time (product_time z.ports z.places) z.value hf hn

theorem allocation {i : ∀ u, I u} (hi : Runs e (fun u => a u (i u))) :
    Query e a (fun u =>
      (Return.bestTrial (full u) (allJ u) (ne u) (loc u) (q u) (d u) (l u) (h u) (K u) (G u)).y
        (i u)) :=
  portions_time z.ports z.inj z.mass (z.shift hi) (median_time z.ports z.inj z.mass (z.shift hi))

end Scores
end ATSP.Runtime.ReturnTime
