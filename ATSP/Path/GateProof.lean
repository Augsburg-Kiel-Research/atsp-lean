/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.GateChoice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exclusion of a simultaneous failure at all path candidates -/

@[expose] public section
namespace ATSP.Path.Short
open Finset ATSP.Local Rank

open ATSP.Certificate.Tour ATSP.Certificate.Tour.Table ATSP.Scale.Ports

variable {I O U : Type*} [Fintype I] [Fintype O] {r : Scales.Row}
    {L : Table.Labels I U r} {R : Table.Labels O U r} {G : Table.Geometry U}
    (M : Table.Model L R G)

theorem vertex_of_best (hb : Bounds r) {ξ : ℚ}
    (other : ∀ i j, bonus M i j ≤ h + K * (1-G.length i j))
    (piv : ∀ v, (point M v).Rows ξ) (u v : U)
    (hu : ∀ i, (point M u).before 0.2 ≤ (point M i).before 0.2)
    (hv : ∀ i, (point M v).after 0.22 ≤ (point M i).after 0.22) (w : U) :
    Vertex (point M w) ((point M u).before 0.2) ((point M v).after 0.22)
      (min η (delta L R G)) ξ := by
  have cmp (i j) : Planes (point M i) (point M j) (min η (delta L R G))
      (h + K*(1-G.length i j)) :=
    let p := (port_bound M hb i j).planes
    ⟨p.small.trans (other i j),p.tilted.trans (other i j),p.steep.trans (other i j)⟩
  let l := cmp (G.pred w) w
  let t := cmp w (G.succ w)
  exact ⟨piv w,
    (add_le_add_left (add_le_add_left (hu (G.pred w)) _) _).trans l.small,
    (sub_le_sub (add_le_add_left (add_le_add_left (hu (G.pred w)) _) _) le_rfl).trans l.tilted,
    (add_le_add_left (add_le_add_right (hv (G.succ w)) _) _).trans t.small,
    (add_le_add_left (add_le_add_right (hv (G.succ w)) _) _).trans t.steep⟩

theorem excluded [Fintype U] (hb : Bounds r) (i j : U) (ξ : ℚ)
    (hn : 0 ≤ ξ) (main : bonus M i j = h - ξ)
    (other : ∀ i j, bonus M i j ≤ h + K * (1-G.length i j))
    (piv : ∀ v, (point M v).Rows ξ) : False := by
  obtain ⟨u,_,hu⟩ := exists_min_image univ (fun i => (point M i).before 0.2) ⟨i,mem_univ _⟩
  obtain ⟨v,_,hv⟩ := exists_min_image univ (fun j => (point M j).after 0.22) ⟨j,mem_univ _⟩
  have vert := vertex_of_best M hb other piv u v (fun i => hu i (mem_univ _))
    (fun j => hv j (mem_univ _))
  have p : Planes (point M i) (point M j) (min η (delta L R G)) (h-ξ) := by
    rw [← main]
    exact (port_bound M hb i j).planes
  have best : Minimum (point M i) (point M j) (point M u) (point M v)
      (min η (delta L R G)) ξ :=
    ⟨hn,((M.input i).F_range (G.r_range i)).1,((M.input u).F_range (G.r_range u)).1,
      p,vert _,vert _,vert _,vert _⟩
  rcases le_total η (delta L R G) with h₁|h₁
  · rw [min_eq_left h₁] at best
    exact large best
  let p := fun i => point M (L.loc i)
  let q := fun j => point M (R.loc j)
  let A := fun i j => 1-G.length (L.loc i) (R.loc j)
  let D := fun j i => 1-G.length (R.loc j) (L.loc i)
  have he : min η (delta L R G) =
      gap L R G + avg R.lower (fun j => avg L.lower (D j)) := min_eq_right h₁
  exact small best (vertex_mean L.lower_law (p := p) (fun _ => vert _))
    (vertex_mean R.lower_law (p := q) (fun _ => vert _)) he
    (forward_mean (s := A) L.lower_law R.lower_law fun i j =>
      ((port_bound M hb _ _).planes.steep).trans (other _ _))
    (backward_mean (s := D) L.lower_law R.lower_law (fun j i =>
      ((port_bound M hb _ _).reverse).trans (other _ _)) (input_average M) (output_average M) he)

variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset V} {x : Amount V}
    {A : Finset (Finset V)} {Y : A → ℚ}
    {L : Table.Labels I T r} {R : Table.Labels O T r} {G : Table.Geometry T}

/-- A variant of Lemma 23 using the full available reverse saving.
Only three supporting planes and the single-shift pivots are needed. -/
theorem lemma23 [DecidableEq I] [DecidableEq O] (hb : Bounds r)
    (input : Local.Labels x T L.loc L.total) (output : Local.Labels (rev x) T R.loc R.total)
    (M : Table.Model L R G) (inst : Instance x T Y G.length) :
    ∃ C : Finset (Candidate x T), C.card ≤ familySize (Fintype.card V) T.card ∧
      ∃ H ∈ C, succeeds H Y (bonus M) :=
  sufficient input output M inst _ (excluded M hb)

end ATSP.Path.Short
