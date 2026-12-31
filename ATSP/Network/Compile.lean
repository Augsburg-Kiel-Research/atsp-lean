/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Bands
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compiling a table of fractional selections to gate stages -/

@[expose] public section
namespace ATSP.Network.Portions
open Finset Stages Deletion
variable {V G : Type*} [Fintype V] {x : Amount V} {m n : ℕ}

def lines (x : Amount V) (b : (V × V) → Fin m → Bands G) :
    Line V (Packet V (cuts x b)) G m where
  arc := Prod.fst
  amount a := 2 * portion (cuts x b) x a
  action a i := (b a.1 i).useAt (x a.1) a.2

theorem zero_mem (x : Amount V) (b : (V × V) → Fin m → Bands G) : 0 ∈ cuts x b :=
  mem_insert_self _ _

theorem mass_mem (x : Amount V) (b : (V × V) → Fin m → Bands G) (a : V × V) :
    x a ∈ cuts x b :=
  mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image_of_mem x (mem_univ a))))

theorem cuts_known (x : Amount V) (b : (V × V) → Fin m → Bands G) (a : V × V) (i : Fin m) :
    (b a i).Known (x a) (cuts x b) :=
  ⟨mem_insert_of_mem (mem_union_left _ (mem_union_right _
    (mem_image.mpr ⟨(a,i),mem_univ _,rfl⟩))),
   mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨(a,i),mem_univ _,rfl⟩))⟩

def select (o : Bool) (w : G → ℚ) (p : G × G) : ℚ := w (if o then p.2 else p.1)

theorem load [Fintype G] {b : (V × V) → Fin m → Bands G} {t : G → ℚ}
    (hf : ∀ a i, (b a i).Fits (x a))
    (ht : ∀ (o : Bool) (w : G → ℚ), ∑ i, ∑ a, 2 * (b a i).eval (select o w) =
        ∑ g, t g * w g) : (lines x b).Loads t := by
  intro o w
  rw [← ht o w,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [← Bands.sum (zero_mem x b) (mass_mem x b a) (hf a i) (cuts_known x b a i),mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [lines,Line.assign,mul_assoc]
  cases (b a i).useAt (x a) j.val <;> rfl

theorem bill {b : (V × V) → Fin m → Bands G} (hx : ∀ a, 0 ≤ x a) (c : V → V → ℚ) :
    ∑ a, c ((lines x b).arc a).1 ((lines x b).arc a).2 * (lines x b).amount a =
      2 * price c x := by
  rw [price,← Fintype.sum_prod_type' (f := fun i j => c i j * x (i,j)),mul_sum]
  simp only [lines,mul_comm (c _ _) (2 * _)]
  rw [aggregate (zero_mem x b) hx (mass_mem x b) (fun e => c e.1 e.2)]
  exact sum_congr rfl fun _ _ => by ring

variable [DecidableEq V] {B : Finset V} {Y : Prices.Shore B → ℚ} {π : V → ℚ}
    {f : Fin n → Node x Y} {d e : Fin n → ℚ} {c : DirectedMetric V}

theorem toll_price (hx : TourFeasible x) (h : Prices.System 0 (Prices.arcCost c) x Y π) :
    price (Path.toll Y) x = price c.cost x := by
  have he (i j : V) :
      Path.toll Y i j * x (i,j) =
        c.cost i j * x (i,j) + x (i,j) * (Path.potential Y π i - Path.potential Y π j) := by
    rcases (hx.nonneg (i,j)).eq_or_lt with hz|hp
    · simp [← hz]
    rw [Path.arc_cost h hp]
    ring
  simp only [price,he,sum_add_distrib,mul_sub,sum_sub_distrib]
  rw [sum_comm (f := fun i j => x (i,j) * Path.potential Y π j)]
  have he' (i : V) :
      ∑ j, x (i,j) * Path.potential Y π i = ∑ j, x (j,i) * Path.potential Y π i := by
    rw [← sum_mul,← sum_mul,sub_eq_zero.mp (hx.balance i)]
  simp [he']

def compile {b : (V × V) → Fin m → Bands (Gate n)} (hx : TourFeasible x)
    (k : Fin (m+1)) (hf : ∀ a i, (b a i).Fits (x a))
    (ht : ∀ (o : Bool) (w : Gate n → ℚ), ∑ i, ∑ a, 2 * (b a i).eval (select o w) =
        ∑ g, gateLoad d e g * w g)
    (hp : ∀ i, 0 ≤ d i ∧ d i ≤ e i)
    (hs : ∀ a i g g', (lines x b).action a i = some (g,g') → 0 < (lines x b).amount a →
      (lines x b).right k (a,i.castSucc) ∈ (f g.1).zone ∧
      (lines x b).left k (a,i.succ) ∈ (f g'.1).zone) :
    Routing (Packet V (cuts x b)) m f d e where
  line := lines x b
  center := k
  flow := conserved (zero_mem x b) hx (mass_mem x b) 2
  nn := fun a => mul_nonneg (by decide) (portion_nn _ _ _)
  supports := by
    intro a ha
    have hh := active (pos_of_mul_pos_right ha (by decide))
    exact hh.1.trans_le hh.2
  loads := load hf ht
  positive := hp
  sites := hs

end ATSP.Network.Portions
