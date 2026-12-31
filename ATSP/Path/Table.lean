/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.SameSide
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # The simple path table inside each support component (Appendices G and H) -/

@[expose] public section
namespace ATSP.Path
open Finset Prices

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}
variable {d : Metrics x} {v : V}

/-- Endpoints belong to the component. The list stores all destinations
in the ambient graph. -/
structure Middle (x : Amount V) (v : V) where
  start : component x v
  stop : component x v
  path : List V
  route : Route x (component x v) start.val stop.val path

def Middle.tolls (Y : Shore {s,t} → ℚ) (m : Middle x v) :=
  Network.charge (toll Y) m.start.val m.path

def Middle.covers (Y : Shore {s,t} → ℚ) (m : Middle x v) :=
  coverage Y m.start.val m.path

theorem Route.dist_bound (hd : Internal Y d)
    {i j : component x v} {l : List V} (hr : Route x (component x v) i.val j.val l) :
    (d v).cost i j ≤ Network.charge (toll Y) i.val l := by
  induction l generalizing i with
  | nil =>
    have he : i.val = j.val := hr.walk.2
    rw [Subtype.ext he,(d v).diag]
    exact le_rfl
  | cons u l ih =>
    let k : component x v := ⟨u,hr.tail.start⟩
    exact ((d v).triangle i k j).trans
      (add_le_add ((hd v).arc i k hr.walk.1.rel) (ih (i := k) hr.tail))

theorem half_nonneg (hn : ∀ A, 0 ≤ Y A) (i : V) : 0 ≤ halfPrice Y i :=
  sum_nonneg fun A _ => by split; exact div_nonneg (hn A) (by decide); exact le_rfl

theorem Middle.le_mass (m : Middle x v)
    (H : System (terminals s t) (arcCost c) x Y π) :
    m.covers Y ≤ componentMass x Y v := by
  refine sum_le_sum fun A _ => ?_
  rcases (H.nonneg A).eq_or_lt with hz | hp
  · simp [← hz]
  by_cases h : A.val ⊆ component x v
  · rw [ite_eq_left h]
    exact mul_le_of_le_one_right hp.le (hit_le _ _ _)
  · have hd : Disjoint (component x v) A.val :=
      disjoint_left.mpr fun i hi hi' => h (shore_inside H hp hi' hi)
    rw [ite_eq_right h,hit_of_disjoint m.route hd,mul_zero]

structure Table (x : Amount V) (Y : Shore {s,t} → ℚ) where
  route : ∀ v, component x v × component x v → Middle x v
  start : ∀ v a, (route v a).start = a.1
  stop : ∀ v a, (route v a).stop = a.2
  simple : ∀ v a, (a.1.val :: (route v a).path).Nodup
  once : ∀ v a A, 0 < Y A → Once A.val a.1.val (route v a).path

theorem table_exists (H : System (terminals s t) (arcCost c) x Y π) : Nonempty (Table x Y) := by
  let A := univ.filter (fun S => 0 < Y S)
  have mem {S} (h : S ∈ A) := (mem_filter.mp h).2
  have one (v : V) (a : component x v × component x v) :
      ∃ l, Route x (component x v) a.1.val a.2.val l ∧
        (a.1.val :: l).Nodup ∧ ∀ S, 0 < Y S → Once S.val a.1.val l := by
    obtain ⟨l,hl⟩ := route_of_reach a.1.property
      (strong_component x v _ a.1.property _ a.2.property)
    obtain ⟨m,hm,nd,ho⟩ := normalize A (fun S => S.val)
      (fun i hi j hj => H.laminar i j (mem hi) (mem hj))
      (fun i hi => H.strong i (mem hi))
      (fun i hi => or_iff_not_imp_left.mpr fun h => by
        obtain ⟨u,hu,hu'⟩ := not_disjoint_iff.mp h
        exact shore_inside H (mem hi) hu' hu) hl
    exact ⟨m,hm,nd,fun S h => ho S (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  choose L hr hs ho using one
  exact ⟨fun v a => ⟨a.1,a.2,L v a,hr v a⟩,fun _ _ => rfl,fun _ _ => rfl,hs,ho⟩

variable (T : Table x Y)

theorem Table.coverage_eq (hn : ∀ A, 0 ≤ Y A) (v : V) (a : component x v × component x v) :
    (T.route v a).covers Y = (T.route v a).tolls Y + halfPrice Y a.1.val + halfPrice Y a.2.val := by
  have he := (T.route v a).route.walk
  rw [T.start,T.stop] at he
  rw [Middle.covers,Middle.tolls,T.start]
  exact ATSP.Path.coverage_eq _ he (T.once v a) hn

theorem Table.cost_bounds (hd : Internal Y d) (hn : ∀ A, 0 ≤ Y A) (v : V)
    (a : component x v × component x v) :
    (d v).cost a.1 a.2 ≤ (T.route v a).tolls Y ∧
    (T.route v a).tolls Y ≤ (T.route v a).covers Y := by
  constructor
  · have h := Route.dist_bound hd (T.route v a).route
    rw [T.start,T.stop] at h
    rw [Middle.tolls,T.start]
    exact h
  · rw [T.coverage_eq hn]
    linarith [half_nonneg hn a.1.val,half_nonneg hn a.2.val]

theorem Table.maximum (v : V) : ∃ a, ∀ b,
    (T.route v b).covers Y ≤ (T.route v a).covers Y := by
  let i : component x v := ⟨v,self_component x v⟩
  obtain ⟨a,_,hm⟩ := exists_max_image univ (fun a => (T.route v a).covers Y)
    ⟨(i,i),mem_univ _⟩
  exact ⟨a,fun b => hm b (mem_univ _)⟩

noncomputable def Table.diameter (v : V) :=
  (T.route v (T.maximum v).choose).covers Y

theorem Table.bound (v : V) (a : component x v × component x v) :
    (T.route v a).covers Y ≤ T.diameter v :=
  (T.maximum v).choose_spec a

end ATSP.Path
