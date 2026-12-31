/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scale.Density
public import ATSP.Certificate.Tour.Scales
import Mathlib.Tactic.Linarith

/-!
# From scale rows to the common untrimmed law

The accumulated mass at the beginning of a row is prev + q and its first
moment is prev times the new scale. Adding the atom and the logarithmic
density preserves this invariant. A threshold equal to the next scale is
processed in the current row, before the next atom.
-/

@[expose] public section
noncomputable section
namespace ATSP.Scale

open ATSP.Certificate.Tour.Scales

def stop : ℝ → List Row → ℝ
  | t, [] => t
  | t, w :: ws => stop (t * w.ratio.value) ws

def lastWeight : ℝ → List Row → ℝ
  | p, [] => p
  | _, w :: ws => lastWeight (fraction w.l) ws

/-- Rational comparisons choose a row, with the last row also covering
thresholds beyond the support. -/
inductive Selected (r : ℝ) : ℝ → List Row → Row → Prop where
  | here {t w ws} (lo : t < r) (hi : r ≤ t * w.ratio.value ∨ ws = []) :
      Selected r t (w :: ws) w
  | later {t w ws z} (lo : t * w.ratio.value < r)
      (next : Selected r (t * w.ratio.value) ws z) : Selected r t (w :: ws) z

variable {p t q r : ℝ} {μ ν : Law} {w : Row} {ws : List Row}

theorem Selected.mem (h : Selected r t ws w) : w ∈ ws := by
  induction h with
  | here => exact List.mem_cons_self
  | later _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Selected.unique {z : Row} (h : Selected r t ws w) (g : Selected r t ws z) : w = z := by
  induction h generalizing z with
  | here lo hi =>
    cases g with
    | here => rfl
    | later gt next =>
      rcases hi with le | he
      · exact (gt.not_ge le).elim
      · have hm := next.mem
        simp [he] at hm
  | later gt next ih =>
    cases g with
    | here _ hi =>
      rcases hi with le | he
      · exact (gt.not_ge le).elim
      · have hm := next.mem
        simp [he] at hm
    | later _ next => exact ih next

/-- Zeroth and first moments at a single strict threshold. -/
structure Band (μ : Law) (r t : ℝ) (ws : List Row) (w : Row) : Prop where
  row : Selected r t ws w
  positive : 0 < fraction w.l
  leAlpha : fraction w.l ≤ fraction w.a
  level : 1 / r ≤ fraction w.e
  half : fraction w.e ≤ 1/2
  lower : fraction w.a ≤ min 1 (prob μ r)
  upper : min 1 (prob μ r) ≤ fraction w.b
  exactMoment : moment μ r = fraction w.l * min r (stop t ws)

/-- Global mass and mean facts, including the last row's product bound. -/
structure Final (μ : Law) (u finalL : ℝ) : Prop where
  inside : Block μ 2 u
  scale : u ≤ 27/10
  enough : 1 ≤ mass μ
  excess : mass μ ≤ 1 + 1/100000000
  value : first μ = finalL * u
  factor : finalL * u + 717/200 + 4/100000000 < 5664071/1000000

private structure Prefix (μ : Law) (p t q : ℝ) : Prop where
  time : 2 ≤ t
  inside : Block μ 2 t
  total : mass μ = p + q
  value : first μ = p * t

private theorem next_prefix {L k : ℝ} {T : Finset ℝ} (h : Prefix μ p t q)
    (hp : p ≤ L) (ht : t < t*k) (d : Density T L t (t*k) ν) :
    Prefix (μ ++ (t,L-p) :: ν) L (t*k) (q + L * Real.log k) := by
  have ht0 : 0 < t := by linarith [h.time]
  refine ⟨h.time.trans ht.le,h.inside.append (d.inside.prepend ht (sub_nonneg.mpr hp))
    h.time ht.le, ?_, ?_⟩
  · rw [mass_append,h.total]
    have eq : mass ((t,L-p) :: ν) = L-p + mass ν := by simp [mass]
    rw [eq,d.total,mul_div_cancel_left₀ k ht0.ne']
    ring
  · rw [first_append,h.value]
    have eq : first ((t,L-p) :: ν) = (L-p)*t + first ν := by simp [first]
    rw [eq,d.value]
    ring

private theorem partial_prefix {L k : ℝ} {T : Finset ℝ} (h : Prefix μ p t q)
    (d : Density T L t (t*k) ν) (hr : r ∈ T) (lt : t < r) (le : r ≤ t*k) :
    prob (μ ++ (t,L-p) :: ν) r = L + q + L * Real.log (r/t) ∧
    moment (μ ++ (t,L-p) :: ν) r = L * r := by
  obtain ⟨hp,hm⟩ := d.at_cut hr lt le
  have hp0 : prob μ r = mass μ := h.inside.after lt.le _
  have hm0 : moment μ r = first μ := h.inside.after lt.le _
  have hp' : prob ((t,L-p) :: ν) r = L-p + prob ν r := by simp [prob,below,lt]
  have hm' : moment ((t,L-p) :: ν) r = (L-p)*t + moment ν r := by simp [moment,below,lt]
  rw [prob_append,moment_append,hp0,hm0,hp',hm',h.total,h.value,hp,hm]
  constructor <;> ring

private theorem before_tail {u : ℝ} (h : Block ν t u) (le : r ≤ t) (μ : Law) :
    prob (μ ++ ν) r = prob μ r ∧ moment (μ ++ ν) r = moment μ r := by
  have hp : prob ν r = 0 := h.before le _
  have hm : moment ν r = 0 := h.before le _
  rw [prob_append,moment_append,hp,hm,add_zero,add_zero]
  exact ⟨rfl,rfl⟩

private structure Continuation (T : Finset ℝ) (μ : Law) (p t : ℝ) (ws : List Row) (ν : Law) : Prop where
  incr : t ≤ stop t ws
  inside : Block ν t (stop t ws)
  final : Final (μ ++ ν) (stop t ws) (lastWeight p ws)
  head : ∀ w tail, ws = w :: tail → ∃ ζ, ν = (t, fraction w.l - p) :: ζ ∧
    ∀ q ∈ ζ, t < q.1
  bands : ws ≠ [] → ∀ r ∈ T, t < r → ∃ w, Band (μ ++ ν) r t ws w

set_option maxHeartbeats 800000 in
private theorem extend (T : Finset ℝ) (h : Prefix μ p t q) (valid : Valid p t q ws) :
    ∃ ν, Continuation T μ p t ws ν := by
  induction ws generalizing μ p t q with
  | nil =>
    rw [Valid] at valid
    obtain ⟨ht,hl,hu,hc⟩ := valid
    refine ⟨[],le_rfl, Block.empty _ _,?_, by simp, by simp⟩
    rw [List.append_nil,stop,lastWeight]
    exact ⟨h.inside, ht, h.total.symm ▸ hl, h.total.symm ▸ hu, h.value, hc⟩
  | cons w ws ih =>
    rw [Valid] at valid
    obtain ⟨hL,hp,_,hk,hA,hAB,hB,ha,hb,hb',he,he',rest⟩ := valid
    let L := fraction w.l
    let k := w.ratio.value
    have ht : 0 < t := by linarith [h.time]
    have grow : t < t*k := lt_mul_of_one_lt_right ht hk
    obtain ⟨δ,hd⟩ := density T ht grow hL.le
    let piece := (t,L-p) :: δ
    have hd' : Block piece t (t*k) := hd.inside.prepend grow (sub_nonneg.mpr hp)
    have h' := next_prefix h hp grow hd
    obtain ⟨ν,cont⟩ := ih h' rest
    refine ⟨piece ++ ν,grow.le.trans cont.incr,
      hd'.append cont.inside grow.le cont.incr,?_,?_,?_⟩
    · rw [← List.append_assoc]
      exact cont.final
    · intro w' tail heq
      obtain ⟨rfl,rfl⟩ := List.cons.inj heq
      refine ⟨δ ++ ν, rfl, fun p hp => ?_⟩
      rcases List.mem_append.mp hp with hδ | hν
      · exact hd.strict p hδ
      · exact grow.trans_le (cont.inside.range p hν).1
    · intro _ r hr lo
      rw [← List.append_assoc]
      have he'' := (one_div_le_one_div_of_le ht lo.le).trans he
      rcases le_or_gt r (t*k) with le | gt
      · let W := (μ ++ piece) ++ ν
        have hpre := partial_prefix h hd hr lo le
        have hend := before_tail cont.inside le (μ ++ piece)
        have eq : prob W r = L + q + L * Real.log (r/t) := hend.1.trans hpre.1
        have log0 := Real.log_pos ((one_lt_div ht).mpr lo)
        have logk := Real.log_le_log (div_pos (ht.trans lo) ht) ((div_le_iff₀ ht).mpr
          (le.trans_eq (mul_comm t k)))
        have minEq : min r (stop t (w::ws)) = r := min_eq_left (le.trans cont.incr)
        refine ⟨w,.here lo (.inl le),hL,hA,he'',he',?_,?_,?_⟩
        · exact le_min (hAB.trans hB) ((ha.trans (le_add_of_nonneg_right
            (mul_pos hL log0).le)).trans_eq eq.symm)
        · apply le_trans _ hb
          apply min_le_min le_rfl
          rw [eq]
          have aux := mul_le_mul_of_nonneg_left logk hL.le
          change L + q + L * Real.log (r/t) ≤ L + (q + L * Real.log k)
          rw [add_assoc]
          exact add_le_add_right (add_le_add_right aux _) _
        · rw [minEq]
          exact hend.2.trans hpre.2
      · by_cases hnil : ws = []
        · subst ws
          have fin := cont.final
          rw [stop,lastWeight] at fin
          have pr : prob ((μ ++ piece) ++ ν) r = mass ((μ ++ piece) ++ ν) :=
            fin.inside.after gt.le _
          have mo : moment ((μ ++ piece) ++ ν) r = first ((μ ++ piece) ++ ν) :=
            fin.inside.after gt.le _
          refine ⟨w,.here lo (.inr rfl),hL,hA,he'',he',?_,?_,?_⟩
          · rw [pr,min_eq_left fin.enough]
            exact hAB.trans hB
          · rw [pr,min_eq_left fin.enough,hb' rfl]
          · rw [mo,fin.value,stop,stop,min_eq_right gt.le]
        · obtain ⟨z,hz⟩ := cont.bands hnil r hr gt
          exact ⟨z,.later gt hz.row,hz.positive,hz.leAlpha,hz.level,hz.half,
            hz.lower,hz.upper,hz.exactMoment⟩

/-- A common finite law works simultaneously at all thresholds in T.
The first moment is exact even at a row boundary. -/
theorem raw (T : Finset ℝ) (valid : Valid 0 2 0 ws) (hne : ws ≠ []) :
    ∃ μ, Final μ (stop 2 ws) (lastWeight 0 ws) ∧
      (∀ w tail, ws = w :: tail → ∃ ζ, μ = (2, fraction w.l) :: ζ ∧ ∀ q ∈ ζ, 2 < q.1) ∧
      ∀ r ∈ T, 2 < r → ∃ w, Band μ r 2 ws w := by
  have init : Prefix [] 0 2 0 := ⟨le_rfl,Block.empty _ _, by simp [mass],by simp [first]⟩
  obtain ⟨μ,h⟩ := extend T init valid
  refine ⟨μ,h.final,?_,h.bands hne⟩
  intro w tail he
  simpa only [sub_zero] using h.head w tail he

end ATSP.Scale
