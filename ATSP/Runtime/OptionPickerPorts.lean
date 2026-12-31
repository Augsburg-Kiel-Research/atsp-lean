/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionPickerCertify
public import ATSP.Runtime.EulerPorts

/-! # Reading the two boundary port tables of a short action -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape.ShortPick
open ATSP.Machine Prices ATSP.Certificate.Tour Finset
open Decision (checkPorts Readable HasLabels nonnegative_time)
variable {Ω : Type} {R : Type} [Code R] {e : Ω → R}
theorem universe_time {n : Ω → ℕ} (hn : Runs e n) :
    HasSet e (fun t => arcKey (n t)) (fun _ => univ) := by
  apply (Scan.toSet (a := fun t => arcKey (n t))
    ((order_time hn).product (order_time hn))).congr
  intro t
  apply congrArg (Machine.pack (arcKey (n t)))
  exact Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr
    (List.mem_product.mpr ⟨(BoxLP.finOrder _).option.full _,(BoxLP.finOrder _).option.full _⟩))

variable {n : Ω → ℕ} {x φ : ∀ t, Amount (V (n t))} {T : ∀ t, Finset (V (n t))}
    {i : ∀ t, T t} {s : Scales.Row}

theorem arc_time (hx : HasGraph e x) :
    Readable e (fun t => arcKey (n t)) x := by
  constructor
  intro Γ D inst z f a h ha
  exact flow_time (e := z) (a := fun t => x (f t)) (i := fun t => (a t).1)
    (j := fun t => (a t).2) (hx.base h) ha.fst ha.snd

theorem crossing_time (ht : HasVertices e T) :
    Readable e (fun t => arcKey (n t)) (fun t => enters (T t)) := by
  constructor
  intro Γ D inst z f a h ha
  have u : HasVertices z (fun t => T (f t)) := ht.base h
  exact ((u.mem (i := fun t => (a t).2) ha.snd).conj
    (u.mem (i := fun t => (a t).1) ha.fst).compl).branch (.const 1) (.const 0)

theorem port_time (s : Scales.Row) (i : ∀ t, T t) (hx : HasGraph e x)
    (hφ : HasGraph e φ) (ht : HasVertices e T) :
    Runs e (fun t => (checkPorts (x t) (φ t) (T t) (i t) s).isSome) := by
  have a := (arc_time (difference_time hx hφ)).mul (crossing_time ht)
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

private theorem fields {m : ℕ} {T : Finset (V m)} {i : T} {x φ : Amount (V m)}
    {L : Table.Labels (V m × V m) T s} (h : checkPorts x φ T i s = some L) :
    (∀ j, vertex m (L.loc j).val = if j.2 ∈ T then vertex m j.2 else vertex m i.val) ∧
    L.up = (fun j => (x j - φ j) * enters T j) ∧ L.lo = (fun j => φ j * enters T j) := by
  unfold checkPorts at h
  dsimp only at h
  split at h
  · rw [← Option.some.inj h]
    refine ⟨fun j => ?_,rfl,rfl⟩
    dsimp only
    split <;> rfl
  contradiction

theorem labels_time {L : ∀ t, Table.Labels (V (n t) × V (n t)) (T t) s}
    (hx : HasGraph e x) (hφ : HasGraph e φ) (ht : HasVertices e T)
    (hi : Runs e (fun t => vertex (n t) (i t).val))
    (h : ∀ t, checkPorts (x t) (φ t) (T t) (i t) s = some (L t)) :
    HasLabels e (fun t => arcKey (n t)) (fun t => regionKey (T t)) L := by
  refine ⟨universe_time hx.fst,⟨?_⟩,?_,?_⟩
  · intro Γ D inst z f a hz ha
    have set : HasVertices z (fun t => T (f t)) := ht.base hz
    exact ((set.mem (i := fun t => (a t).2) ha.snd).branch ha.snd (hi.base hz)).congr
      (fun t => ((fields (h (f t))).1 (a t)).symm)
  · rw [show (fun t => (L t).up) = fun t j => (x t j - φ t j) * enters (T t) j from
      funext (fun t => (fields (h t)).2.1)]
    exact (arc_time (difference_time hx hφ)).mul (crossing_time ht)
  · rw [show (fun t => (L t).lo) = fun t j => φ t j * enters (T t) j from
      funext (fun t => (fields (h t)).2.2)]
    exact (arc_time hφ).mul (crossing_time ht)

end ATSP.Runtime.OptionTape.ShortPick
