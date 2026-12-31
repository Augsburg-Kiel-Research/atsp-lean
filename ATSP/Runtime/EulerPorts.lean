/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerCertify
public import ATSP.Runtime.EulerModel

/-! # Checking the two port tables and reading their certified labels -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
@[expose] public section
namespace ATSP.Runtime.Decision
open ATSP.Machine Pricing Reach Prices ATSP.Certificate.Tour Finset

variable {Ω : Type} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {I : Ω → Type} [∀ t, Fintype (I t)] {a : ∀ t, I t ↪ A}

theorem nonnegative_time {f : ∀ t, I t → ℚ} (hu : HasSet e a (fun _ => univ))
    (hf : Readable e a f) : Runs e (fun t => decide (∀ i, 0 ≤ f t i)) := by
  apply (hu.forallMem (fun t i => 0 ≤ f t i) ((Runs.const 0).le (hf.each _))).congr
  intro t
  simp

variable {n : Ω → ℕ} {x φ : ∀ t, Amount (Fin (n t))} {T : ∀ t, Finset (Fin (n t))}
    {i : ∀ t, T t} {s : Scales.Row}

theorem arc_time (hx : HasGraph e x) :
    Readable e (fun t => arcKey (n t)) x := by
  constructor
  intro Γ D inst z f a h ha
  exact Reach.flow_time (e := z) (a := fun t => x (f t)) (u := fun t => (a t).1)
    (v := fun t => (a t).2) (hx.base h) ha.fst ha.snd

theorem crossing_time (ht : HasVertices e T) :
    Readable e (fun t => arcKey (n t)) (fun t => enters (T t)) := by
  constructor
  intro Γ D inst z f a h ha
  exact (Pricing.enters_time (ht.base h) ha.fst ha.snd).congr
    (fun t => enter_eq _ (a t).1 (a t).2)

theorem port_time (s : Scales.Row) (i : ∀ t, T t) (hx : HasGraph e x)
    (hφ : HasGraph e φ) (ht : HasVertices e T) :
    Runs e (fun t => (checkPorts (x t) (φ t) (T t) (i t) s).isSome) := by
  have a := (arc_time (EulerPaths.difference_time hx hφ)).mul (crossing_time ht)
  have b := (arc_time hφ).mul (crossing_time ht)
  have h := universe_time hx.fst
  have c := (a.add b).sum h
  have d := b.sum h
  have cond := (nonnegative_time h a).and ((nonnegative_time h b).and
    (((Runs.const 1).le c).and (((Runs.const (27/100)).le d).and (d.le (.const (Table.rate s.e))))))
  apply cond.congr
  intro t
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,Pi.sub_apply]
  unfold checkPorts
  dsimp only
  split
  · next h => exact ⟨fun _ => rfl,fun _ => h⟩
  · next h => exact ⟨fun k => (h k).elim,fun k => by contradiction⟩

private theorem fields {m : ℕ} {T : Finset (Fin m)} {i : T} {x φ : Amount (Fin m)}
    {L : Table.Labels (Fin m × Fin m) T s} (h : checkPorts x φ T i s = some L) :
    (∀ j, (L.loc j).val.val = if j.2 ∈ T then j.2.val else i.val.val) ∧
    L.up = (fun j => (x j - φ j) * enters T j) ∧ L.lo = (fun j => φ j * enters T j) := by
  unfold checkPorts at h
  dsimp only at h
  split at h
  · rw [← Option.some.inj h]
    refine ⟨fun j => ?_,rfl,rfl⟩
    dsimp only
    split <;> rfl
  contradiction

theorem labels_time {L : ∀ t, Table.Labels (Fin (n t) × Fin (n t)) (T t) s}
    (hx : HasGraph e x) (hφ : HasGraph e φ) (ht : HasVertices e T)
    (hi : Runs e (fun t => (i t).val.val))
    (h : ∀ t, checkPorts (x t) (φ t) (T t) (i t) s = some (L t)) :
    HasLabels e (fun t => arcKey (n t)) (fun t => regionKey (T t)) L := by
  refine ⟨universe_time hx.fst,⟨?_⟩,?_,?_⟩
  · intro Γ D inst z f a hz ha
    have set : HasVertices z (fun t => T (f t)) := ht.base hz
    exact ((set.mem (i := fun t => (a t).2) ha.snd).branch ha.snd (hi.base hz)).congr
      (fun t => ((fields (h (f t))).1 (a t)).symm)
  · rw [show (fun t => (L t).up) = fun t j => (x t j - φ t j) * enters (T t) j from
      funext (fun t => (fields (h t)).2.1)]
    exact (arc_time (EulerPaths.difference_time hx hφ)).mul (crossing_time ht)
  · rw [show (fun t => (L t).lo) = fun t j => φ t j * enters (T t) j from
      funext (fun t => (fields (h t)).2.2)]
    exact (arc_time hφ).mul (crossing_time ht)

end ATSP.Runtime.Decision
