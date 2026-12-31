/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Exterior
public import ATSP.Path.SupportWalk

/-! # Lemma 18 with the actual walks and the original labels -/

@[expose] public section
namespace ATSP.Path
open Finset Network

variable {V E F : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype F]
variable {n : ℕ} [NeZero n]

/-- At symbol zero take the corresponding boundary location, and at
every other symbol use the sampled vertex. -/
def site (z : Fin n → V) (u : V) (i : Fin n) : V := if i = 0 then u else z i

omit [Fintype V] [DecidableEq V] in
theorem transition_eq (d : DirectedMetric V) (z : Fin n → V) (u v : V)
    {i j : Fin n} (h : j ≠ i) :
    transition d z u v i j = d.cost (site z u i) (site z v j) := by
  by_cases hi : i = 0
  · subst i
    simp [transition,site,h]
  · by_cases hj : j = 0 <;> simp [transition,site,hi,hj]

/-- One permutation for each label pair, with a choice of internal walks
attaining the cost bound in expectation. Taking n = 4 gives Lemma 18, with
zero for the exterior and symbols 1, 2 and 3 allowed to coincide in V. -/
theorem exterior_walks (P : Ports V E) (Q : Ports V F) {x : Amount V}
    (hx : TourFeasible (closed P Q x)) (c : V → V → ℚ) (hc : ∀ u v, 0 ≤ c u v)
    (hsc : ∀ u v, Relation.ReflTransGen (fun i j => 0 < x (i,j)) u v)
    (z : Fin n → V) (hn : 2 ≤ n) :
    ∃ (r : E × F → ℚ) (σ : E × F → Equiv.Perm (Fin n)) (walk : E × F → Fin n → List V),
      Coupling P.mass Q.mass r ∧ (∑ a, r a = 1) ∧ (∀ a i, σ a i ≠ i) ∧
      (∀ a i, SupportWalk x (site z (P.loc a.1) i) (site z (Q.loc a.2) (σ a i)) (walk a i)) ∧
      ∑ a, r a * (∑ i, charge c (site z (P.loc a.1) i) (walk a i)) ≤ price c x := by
  obtain ⟨d,route,hroute,cost,_,hd⟩ := support_distances x c hc hsc
  obtain ⟨r,σ,hr,hunit,hσ,hcost⟩ := exterior_assignment P Q hx c d hd z hn
  let walk (a : E × F) (i : Fin n) :=
    route (site z (P.loc a.1) i) (site z (Q.loc a.2) (σ a i))
  refine ⟨r,σ,walk,hr,hunit,hσ,fun _ _ => hroute _ _,?_⟩
  have he (a : E × F) :
      ∑ i, charge c (site z (P.loc a.1) i) (walk a i) =
        tourCost d z (P.loc a.1) (Q.loc a.2) (σ a) := by
    refine sum_congr rfl fun i _ => ?_
    exact (cost _ _).trans (transition_eq _ _ _ _ (hσ a i)).symm
  simpa only [he] using hcost

end ATSP.Path
