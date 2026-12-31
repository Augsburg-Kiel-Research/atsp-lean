/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.LP.Path
public import ATSP.Shortcut
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Directed Euler walks, with prescribed endpoints

Read a walk as a start and a list of destinations. The empty walk consumes no
arc. After taking an arc from s to v, finish the v-to-t walk, then exhaust any
remaining excursions at s and splice them *before* that arc. The residual is
balanced, has no outgoing arc at a visited vertex, and retains every arc into
an unvisited vertex. A cut argument makes the residual empty.

The vertex enumeration is explicit. The fuel bounds the recursion depth
by the number of copies of arcs, which the application must bound separately.
-/

@[expose] public section
namespace ATSP
namespace Network

open Finset Cslib.Algorithms.Lean.TSP

variable {V : Type*}

/-- Nonnegative integer multiplicities, expressed in the rational LP coordinates. -/
def Multiplicities (x : Amount V) : Prop := ∀ e, ∃ n : ℕ, x e = n

theorem Multiplicities.nonneg {x : Amount V} (hx : Multiplicities x) (e : V × V) :
    0 ≤ x e := by
  obtain ⟨n, hn⟩ := hx e
  exact hn.symm ▸ (Nat.cast_nonneg n : (0 : ℚ) ≤ n)

private theorem Multiplicities.zero {x : Amount V} (hx : Multiplicities x) (e : V × V)
    (h : ¬ 1 ≤ x e) : x e = 0 := by
  obtain ⟨n, hn⟩ := hx e
  rw [hn] at h ⊢
  cases n with
  | zero => simp
  | succ n => exact (h (by exact_mod_cast Nat.succ_pos n)).elim

/-- Last vertex of a walk specified by its start and all successive destinations. -/
def finish : V → List V → V
  | s, [] => s
  | _, v :: vs => finish v vs

/-- Sum of the arc charges, including any loops actually traversed. -/
def charge (c : V → V → ℚ) : V → List V → ℚ
  | _, [] => 0
  | s, v :: vs => c s v + charge c v vs

private theorem finish_append (s : V) (xs ys : List V) :
    finish s (xs ++ ys) = finish (finish s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem finish_mem (s : V) (xs : List V) : finish s xs ∈ s :: xs := by
  induction xs generalizing s with
  | nil => exact List.mem_cons_self
  | cons v _ ih => exact List.mem_cons_of_mem _ (ih v)

private theorem charge_append (c : V → V → ℚ) (s : V) (xs ys : List V) :
    charge c s (xs ++ ys) = charge c s xs + charge c (finish s xs) ys := by
  induction xs generalizing s with
  | nil => simp [charge, finish]
  | cons v _ ih => simp only [List.cons_append, charge, finish, ih v, add_assoc]

theorem charge_eq_walkCost (c : DirectedMetric V) (s : V) (xs : List V) :
    charge c.cost s xs = walkCost c.cost s xs (finish s xs) := by
  induction xs generalizing s with
  | nil => exact (c.diag s).symm
  | cons v _ ih => exact congrArg (c.cost s v + ·) (ih v)

variable [Fintype V]

/-- Number of arcs, counted with their multiplicities. -/
def mass (x : Amount V) : ℚ := price (fun _ _ => 1) x

private theorem mass_mono {x y : Amount V} (h : ∀ e, x e ≤ y e) : mass x ≤ mass y := by
  simp only [mass, price, one_mul]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _

private theorem mass_nonneg {x : Amount V} (h : Multiplicities x) : 0 ≤ mass x := by
  simp only [mass, price, one_mul]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => h.nonneg _

variable [DecidableEq V]

/-- Balance with prescribed endpoints. This includes closed walks. -/
def Boundary (s t : V) (x : Amount V) : Prop :=
  ∀ i, div x i = (if i = s then 1 else 0) - (if i = t then 1 else 0)

/-- Spend one copy of the selected directed arc. -/
def eraseArc (x : Amount V) (s v : V) : Amount V := x - Pi.single (s,v) 1

omit [Fintype V] in
private theorem erase_eq (x : Amount V) (s v : V) :
    closePath v s (eraseArc x s v) = x := sub_add_cancel _ _

private theorem Boundary.erase {x : Amount V} {s t : V} (h : Boundary s t x) (v : V) :
    Boundary v t (eraseArc x s v) := by
  intro i
  have he := div_closePath v s (eraseArc x s v) i
  rw [erase_eq, h i] at he
  linarith

omit [Fintype V] in
private theorem Multiplicities.erase {x : Amount V} {s v : V} (hx : Multiplicities x)
    (h : 1 ≤ x (s,v)) : Multiplicities (eraseArc x s v) := by
  intro e
  obtain ⟨n, hn⟩ := hx e
  by_cases he : e = (s,v)
  · subst e
    rw [hn] at h
    have hu : 1 ≤ n := by exact_mod_cast h
    refine ⟨n - 1, ?_⟩
    simp [eraseArc, hn, Nat.cast_sub hu]
  · refine ⟨n, ?_⟩
    simp [eraseArc, he, hn]

omit [Fintype V] in
private theorem erase_le (x : Amount V) (s v : V) (e : V × V) :
    eraseArc x s v e ≤ x e := by
  simp only [eraseArc, Pi.sub_apply, Pi.single_apply]
  split <;> simp

private theorem price_erase (x : Amount V) (s v : V) (c : V → V → ℚ) :
    price c (eraseArc x s v) = price c x - c s v := by
  simp [price, eraseArc, Pi.single_apply, ite_and, mul_sub, sum_sub_distrib]

private theorem mass_erase (x : Amount V) (s v : V) :
    mass (eraseArc x s v) = mass x - 1 := price_erase x s v _

/-- A directed Hierholzer traversal. Return all destinations and the unused arcs. -/
def trace (vertices : List V) : ℕ → V → Amount V → List V × Amount V
  | 0, _, x => ([], x)
  | n + 1, s, x =>
    match vertices.find? (fun v => decide (1 ≤ x (s,v))) with
    | none => ([], x)
    | some v =>
      let path := trace vertices n v (eraseArc x s v)
      let excursion := trace vertices n s path.2
      (excursion.1 ++ v :: path.1, excursion.2)

/-- Count recursive calls in the exact two-recursion evaluation order of
`trace`. This measure does not count arithmetic or list operations. -/
def traceCalls (vertices : List V) : ℕ → V → Amount V → ℕ
  | 0, _, _ => 1
  | n + 1, s, x =>
    match vertices.find? (fun v => decide (1 ≤ x (s,v))) with
    | none => 1
    | some v =>
      let y := eraseArc x s v
      1 + traceCalls vertices n v y + traceCalls vertices n s (trace vertices n v y).2

omit [Fintype V] in
/-- Each spent copy creates two children in the recursion tree. -/
theorem traceCalls_eq (vertices : List V) (n : ℕ) (s : V) (x : Amount V) :
    traceCalls vertices n s x = 2 * (trace vertices n s x).1.length + 1 := by
  induction n generalizing s x with
  | zero => rfl
  | succ n ih =>
    rw [traceCalls, trace]
    cases vertices.find? (fun v => decide (1 ≤ x (s,v))) with
    | none => rfl
    | some v =>
      simp only [ih, List.length_append, List.length_cons]
      omega

private structure TrailSpec (s t : V) (x : Amount V) (p : List V × Amount V) : Prop where
  integral : Multiplicities p.2
  balanced : ∀ i, div p.2 i = 0
  subset : ∀ e, p.2 e ≤ x e
  last : finish s p.1 = t
  saturated : ∀ u ∈ s :: p.1, ∀ v, p.2 (u,v) = 0
  untouched : ∀ v ∉ s :: p.1, ∀ u, p.2 (u,v) = x (u,v)
  costs : ∀ c : V → V → ℚ, charge c s p.1 + price c p.2 = price c x

private theorem stop {x : Amount V} {s t : V} (hx : Multiplicities x)
    (hb : Boundary s t x) (h : ∀ v, x (s,v) = 0) :
    TrailSpec s t x ([], x) := by
  have he : s = t := by
    by_contra hn
    have bal := hb s
    simp [div, h, hn] at bal
    have hp : 0 ≤ ∑ j, x (j,s) := sum_nonneg fun _ _ => hx.nonneg _
    linarith
  subst t
  refine ⟨hx, fun i => ?_, fun _ => le_rfl, rfl, ?_, fun _ _ _ => rfl, ?_⟩
  · rw [hb i, sub_self]
  · simpa using h
  · intro c
    simp [charge]

private theorem splice {s v t : V} {x : Amount V} {p q : List V × Amount V}
    (hp : TrailSpec v t (eraseArc x s v) p) (hq : TrailSpec s s p.2 q) :
    TrailSpec s t x (q.1 ++ v :: p.1, q.2) := by
  refine ⟨hq.integral, hq.balanced, fun e => (hq.subset e).trans
    ((hp.subset e).trans (erase_le x s v e)), ?_, ?_, ?_, ?_⟩
  · change finish s (q.1 ++ v :: p.1) = t
    rw [finish_append, hq.last]
    exact hp.last
  · intro u hu w
    change u ∈ s :: (q.1 ++ v :: p.1) at hu
    rw [← List.cons_append, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hq.saturated u hu w
    · exact le_antisymm ((hq.subset _).trans (hp.saturated u hu w).le)
        (hq.integral.nonneg _)
  · intro w hw u
    change w ∉ s :: (q.1 ++ v :: p.1) at hw
    rw [← List.cons_append, List.mem_append, not_or] at hw
    have hne : (u,w) ≠ (s,v) :=
      fun he => hw.2 (List.mem_cons.mpr (.inl (congrArg Prod.snd he)))
    change q.2 (u,w) = _
    rw [hq.untouched w hw.1, hp.untouched w hw.2]
    simp [eraseArc, hne]
  · intro c
    change charge c s (q.1 ++ v :: p.1) + price c q.2 = _
    rw [charge_append, hq.last, charge]
    have h := hp.costs c
    rw [price_erase] at h
    linarith only [h, hq.costs c]

private theorem trace_spec {vertices : List V} (hv : ∀ i, i ∈ vertices) (n : ℕ)
    {s t : V} {x : Amount V} (hx : Multiplicities x) (hb : Boundary s t x)
    (hm : mass x ≤ n) : TrailSpec s t x (trace vertices n s x) := by
  induction n generalizing s t x with
  | zero =>
    apply stop hx hb
    intro v
    apply hx.zero
    intro h
    have hlow := mass_nonneg (hx.erase h)
    rw [mass_erase] at hlow
    simp only [Nat.cast_zero] at hm
    linarith
  | succ n ih =>
    rw [trace]
    cases he : vertices.find? (fun v => decide (1 ≤ x (s,v))) with
    | none =>
      apply stop hx hb
      exact fun v => hx.zero _ fun h => List.find?_eq_none.mp he v (hv v) (decide_eq_true h)
    | some v =>
      have he' : 1 ≤ x (s,v) := by simpa using List.find?_some he
      have hm' : mass (eraseArc x s v) ≤ n := by
        rw [mass_erase]
        rw [Nat.cast_succ] at hm
        linarith
      have hp := ih (hx.erase he') (hb.erase v) hm'
      have hbal : Boundary s s (trace vertices n v (eraseArc x s v)).2 :=
        fun i => by rw [hp.balanced i, sub_self]
      have hq := ih hp.integral hbal ((mass_mono hp.subset).trans hm')
      exact splice hp hq

/-- A spanning Euler walk consumes every arc copy, as seen by all arc prices. -/
structure EulerWalk (s t : V) (x : Amount V) (xs : List V) : Prop where
  last : finish s xs = t
  spans : ∀ v, v ∈ s :: xs
  costs : ∀ c : V → V → ℚ, charge c s xs = price c x

private theorem complete {s t : V} {x : Amount V} {p : List V × Amount V}
    (hp : TrailSpec s t x p)
    (hcut : ∀ S : Finset V, S.Nonempty → s ∉ S → t ∉ S → 0 < incoming x S) :
    EulerWalk s t x p.1 ∧ p.2 = 0 := by
  let S := univ \ (s :: p.1).toFinset
  have unseen (v : V) : v ∈ S ↔ v ∉ s :: p.1 := by simp [S]
  have allmem (v : V) : v ∈ s :: p.1 := by
    by_contra hn
    have hs : s ∉ S := fun h => (unseen _).mp h List.mem_cons_self
    have ht : t ∉ S := fun h => (unseen _).mp h (hp.last ▸ finish_mem s p.1)
    have hpos := hcut S ⟨v, (unseen v).mpr hn⟩ hs ht
    have hz : incoming x S = 0 := by
      apply sum_eq_zero
      intro i hi
      apply sum_eq_zero
      intro j hj
      have hj' : j ∈ s :: p.1 :=
        by_contra fun h => (mem_sdiff.mp hj).2 ((unseen j).mpr h)
      rw [← hp.untouched i ((unseen i).mp hi), hp.saturated j hj']
    exact hpos.ne hz.symm
  have hr : p.2 = 0 := by
    funext e
    exact hp.saturated e.1 (allmem e.1) e.2
  refine ⟨⟨hp.last, allmem, fun c => ?_⟩, hr⟩
  have he := hp.costs c
  rw [hr] at he
  simpa [price] using he

/-- The ceiling is exact on integral data. -/
def fuel (x : Amount V) : ℕ := (mass x).ceil.toNat

omit [DecidableEq V] in
theorem mass_le_fuel (x : Amount V) : mass x ≤ fuel x := by
  apply Rat.le_ceil.trans
  exact_mod_cast Int.self_le_toNat (mass x).ceil

/-- Execute the directed Euler algorithm in the given vertex order. -/
def euler (vertices : List V) (s : V) (x : Amount V) : List V :=
  (trace vertices (fuel x) s x).1

/-- The cut needed for a spanning trail is only required away from the terminals. -/
theorem euler_spec {vertices : List V} (hv : ∀ i, i ∈ vertices) {s t : V} {x : Amount V}
    (hx : Multiplicities x) (hb : Boundary s t x)
    (hcut : ∀ S : Finset V, S.Nonempty → s ∉ S → t ∉ S → 0 < incoming x S) :
    EulerWalk s t x (euler vertices s x) :=
  (complete (trace_spec hv (fuel x) hx hb (mass_le_fuel x)) hcut).1

omit [Fintype V] [DecidableEq V] in
private theorem charge_one (s : V) (xs : List V) :
    charge (fun _ _ => 1) s xs = xs.length := by
  induction xs generalizing s with
  | nil => simp [charge]
  | cons v _ ih => simp [charge, ih v, add_comm]

omit [DecidableEq V] in
theorem EulerWalk.length_eq {s t : V} {x : Amount V} {xs : List V}
    (h : EulerWalk s t x xs) : (xs.length : ℚ) = mass x :=
  (charge_one s xs).symm.trans (h.costs _)

omit [Fintype V] in
private theorem count_charge (s : V) (xs : List V) (a b : V) :
    charge (fun i j => if i = a ∧ j = b then 1 else 0) s xs =
      ((List.zip (s :: xs) xs).count (a,b) : ℚ) := by
  induction xs generalizing s with
  | nil => simp [charge]
  | cons v vs ih =>
    simp [charge, ih v, List.count_cons, beq_iff_eq, add_comm]

/-- Every ordered pair is traversed with its prescribed multiplicity. -/
theorem EulerWalk.arc_count {s t : V} {x : Amount V} {xs : List V}
    (h : EulerWalk s t x xs) (a b : V) :
    ((List.zip (s :: xs) xs).count (a,b) : ℚ) = x (a,b) := by
  rw [← count_charge, h.costs]
  simp [price, ite_and]

theorem EulerWalk.shortcut_spec {s t : V} {x : Amount V} {xs : List V}
    (h : EulerWalk s t x xs) (c : DirectedMetric V) :
    Hamiltonian s t (shortcut s t xs) ∧ walkCost c.cost s (shortcut s t xs) t ≤ price c.cost x := by
  have sp : Spans s t xs := fun v hs _ => (List.mem_cons.mp (h.spans v)).resolve_left hs
  obtain ⟨ham, le⟩ := ATSP.shortcut_spec c sp
  have cost := charge_eq_walkCost c s xs
  rw [h.last, h.costs] at cost
  exact ⟨ham, le.trans cost.ge⟩

theorem EulerWalk.hamiltonian {s t : V} {x : Amount V} {xs : List V}
    (h : EulerWalk s t x xs) :
    ∃ ys, Hamiltonian s t ys ∧ ∀ c : DirectedMetric V, walkCost c.cost s ys t ≤ price c.cost x := by
  have sp : Spans s t xs := fun v hs _ => (List.mem_cons.mp (h.spans v)).resolve_left hs
  refine ⟨_, ?_, fun c => (h.shortcut_spec c).2⟩
  exact ⟨fun v hs ht => by simp [shortcut, sp v hs ht, hs, ht],
    List.nodup_dedup _, by simp [shortcut], by simp [shortcut]⟩

end Network

open Finset Network Cslib.Algorithms.Lean.TSP
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every integral point of the circulation relaxation yields a tour based at
any root. The same list works for every directed metric. -/
theorem TourFeasible.hamiltonian {x : Amount V} (h : TourFeasible x)
    (hx : Multiplicities x) (r : V) :
    ∃ ys, Hamiltonian r r ys ∧ ∀ c : DirectedMetric V, walkCost c.cost r ys r ≤ price c.cost x := by
  have hb : Boundary r r x := fun i => by rw [h.balance, sub_self]
  have hv : ∀ v : V, v ∈ (univ : Finset V).toList := fun _ => mem_toList.mpr (mem_univ _)
  have he := euler_spec hv hx hb fun S hS hs _ =>
    zero_lt_one.trans_le (h.cut S hS fun eq => hs (eq.symm ▸ mem_univ r))
  exact he.hamiltonian

/-- Every integral point of the path relaxation yields a Hamiltonian path.
The return arc is unnecessary and may coincide with a real arc. -/
theorem PathFeasible.hamiltonian {x : Amount V} {s t : V} (h : PathFeasible s t x)
    (hx : Multiplicities x) :
    ∃ ys, Hamiltonian s t ys ∧ ∀ c : DirectedMetric V, walkCost c.cost s ys t ≤ price c.cost x := by
  have hv : ∀ v : V, v ∈ (univ : Finset V).toList := fun _ => mem_toList.mpr (mem_univ _)
  have he := euler_spec hv hx (show Boundary s t x from h.balance) fun S hS hs ht =>
    zero_lt_one.trans_le (h.cut S hS hs ht)
  exact he.hamiltonian

end ATSP
