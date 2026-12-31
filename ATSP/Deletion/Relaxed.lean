/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Trace
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Separate wire ends for splicing at component boundaries -/

@[expose] public section

namespace ATSP.Deletion
open Finset Network Network.Portions Network.Stages
variable {V : Type*} [DecidableEq V] [Fintype V] {B S W M : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n}

structure Relaxed (F : Control f S) (M : Finset V) where
  p : ∀ i, Allocation x (f i).zone (F.paidInput i) (F.e i)
  rules : ∀ i, F.Rules i (p i)
  left : Link (Layout.Labels p) (n+n) → ℚ
  right : Link (Layout.Labels p) (n+n) → ℚ
  active : Gate n → ℚ
  agree : ∀ e, (e.2 ≠ Layout.center n ∨ ∃ i, e.1.1.1 ∈ F.W i ∧ e.1.1.2 ∈ F.W i) → left e = right e
  valid : ∀ e, left e ≠ 0 ∨ right e ≠ 0 → 0 < e.1.2.val ∧ e.1.2.val ≤ x e.1.1
  bal : ∀ π : Ports V (Layout.Labels p) (Gate n) (n+n) → ℚ, ∑ e, left e * π ((lines x (Layout.table p)).wire e).1 =
      ∑ e, right e * π ((lines x (Layout.table p)).wire e).2
  color : ∀ a : Layout.Labels p, right (a,input 0) ≠ 0 →
    ∀ i, a.1.1 ∈ F.W i → a.1.2 ∈ F.W i → (a.1.1 ∈ M ↔ a.1.2 ∈ M)
  required : ∀ i, active (i,0) ≠ 0
  incoming : ∀ g, active g ≠ 0 → ∃ e, ((lines x (Layout.table p)).wire e).2 = .inr g ∧ right e ≠ 0
  outgoing : ∀ g, active g ≠ 0 → ∃ e, ((lines x (Layout.table p)).wire e).1 = .inr g ∧ left e ≠ 0
  entered : ∀ g e, ((lines x (Layout.table p)).wire e).2 = .inr g → right e ≠ 0 → active g ≠ 0
  joined : let D := lines x (Layout.table p)
    ∀ g, active g ≠ 0 → ∀ i j, (D.wire i).2 = .inr g → (D.wire j).1 = .inr g →
      right i ≠ 0 → left j ≠ 0 →
      (D.right (Layout.center n) i ∈ M ↔ D.left (Layout.center n) j ∈ M) ∧
      (∀ k ∈ demand f g, D.right (Layout.center n) i ∈ M ↔ k ∈ M) ∧
      ∃ l, Path.Route x (f g.1).zone (D.right (Layout.center n) i) (D.left (Layout.center n) j) l ∧
        demand f g ⊆ (D.right (Layout.center n) i :: l).toFinset ∧
        ∀ k ∈ D.right (Layout.center n) i :: l, D.right (Layout.center n) i ∈ M ↔ k ∈ M

end ATSP.Deletion
