/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Both

/-! # Computing the complete list of special walks -/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Pivot
open Finset ATSP.Path Scale.Ports Certificate.Tour Rank Local
open Process (Walk)

variable {V : Type} [DecidableEq V] [Fintype V] [BoxLP.Order V] {T : Finset V} {x : Amount V}
    {A : Finset (Finset V)} {Y : A → ℚ} {s : Scales.Row}
    {R W : Table.Labels (V × V) T s} {G : Table.Geometry T}
    {solver : Optimize.Solver}

def initial (L : List V) (As : List (Finset V)) (x : Amount V) (T : Finset V)
    (e : T × T) : Walk V :=
  (e.1.val,e.2.val,Paths.normalize L x T As e.1
    ((Paths.shortest L x T (fun _ _ => 0) e.1 e.2).getD []))

def generate (solver : Optimize.Solver) : Generator V :=
  fun L As x T vs _ Y d =>
    ((vs.product vs).map (initial L As x T)) ++
      vs.flatMap (both solver L As x vs Y d)

private theorem flat_bound {I J : Type} (vs : List I) (f : I → List J)
    {m : ℕ} (size : ∀ i, (f i).length ≤ m) :
    (vs.flatMap f).length ≤ vs.length * m := by
  induction vs with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (size i)

theorem adequate (ok : Optimize.Correct solver) : Adequate (V := V) (generate solver) := by
  intro L As x T vs A Y s R W G full enum covers size h input output M U hu p exclude
  let b : Board x T A := ⟨L,full,As,enum,vs,covers,size,h.shores,h.strong⟩
  have piv := both_spec b ok h input output M
  let rows := both solver L As x vs Y G.length
  let C := generate solver L As x T vs A Y G.length
  refine ⟨?_,?_⟩
  · have bound := flat_bound vs rows (fun v => (piv v).1)
    simp only [generate,List.length_append,List.length_map,prod_length]
    exact Nat.add_le_add (Nat.mul_le_mul size size) (bound.trans (Nat.mul_le_mul_right _ size))
  · by_contra no
    have failed (H : Candidate x T) (hm : (H.start.val,H.stop.val,H.trail) ∈ C) :
        ¬ H.Good Y U p := fun good => no ⟨H,hm,good⟩
    have miss (e : T × T) : ¬ (b.table e).Good Y U p := by
      apply failed
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨e,List.mem_product.mpr ⟨covers _,covers _⟩,rfl⟩)
    obtain ⟨i,j,ξ,w⟩ := table_failure h.nonneg h.length hu
      (fun e => ⟨rfl,rfl,b.trace_spec e.1 e.2⟩) miss
    refine exclude i j ξ w fun v => (piv v).2 i j ξ ?_
    intro z hz hz'
    let H : Candidate x T := ⟨⟨z.1,hz'.start⟩,⟨z.2.1,hz'.stop⟩,z.2.2,hz'⟩
    apply w.failed H
    exact failed H (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,covers _,hz⟩))

end ATSP.Runtime.Pivot
