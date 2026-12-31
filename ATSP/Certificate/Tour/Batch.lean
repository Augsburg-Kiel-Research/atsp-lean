/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Table
public import ATSP.Certificate.Tour.Mask

/-!
# Grouped verifier for all 25 threshold choices on a scale row

A multiplier vector is an arbitrary natural number, read in base 2³⁰ from
the least significant digit. A missing digit means zero. The first digits
give the threshold-specific multipliers. The others address keys that are
unchanged across all 25 cases. The soundness proof handles untrusted inputs,
including repeated keys, short vectors, and unused high digits.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Table

structure Summary where
  top : ℕ
  mass : ℤ
  code : ℤ

def summarize : Expr → Summary
  | .var j => ⟨j,1,Expr.base^j⟩
  | .add a b =>
    let x := summarize a
    let y := summarize b
    ⟨max x.top y.top,x.mass+y.mass,x.code+y.code⟩
  | .scale c a =>
    let x := summarize a
    ⟨x.top,|c| * x.mass,c*x.code⟩

theorem summary_eq (e : Expr) :
    summarize e = ⟨e.top,e.mass,e.encode 0⟩ := by
  induction e with
  | var j => simp [summarize,Expr.top,Expr.mass,Expr.encode]
  | add v w hv hw => rw [summarize,hv,hw]; rfl
  | scale k v hv => rw [summarize,hv]; rfl

def Summary.valid (v : Summary) : Bool :=
  decide (v.top ≤ 308) && decide (v.mass < Expr.Mask.mark) && Expr.Mask.positive v.code

def Summary.supported (z : ℕ → ℚ) (s : Summary) : Prop :=
  ∃ e : Expr, summarize e = s ∧ e.eval z ≤ 0

theorem Summary.reject {z : ℕ → ℚ} {s : Summary} (h : s.valid = true)
    (hs : s.supported z) (hz : z 0 = 1) (hx : ∀ j, 0 ≤ z j ∧ z j ≤ 1) : False := by
  rcases hs with ⟨e,rfl,he⟩
  simp only [summary_eq,valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (Expr.positive (Expr.Mask.correct h.1.1 h.1.2 h.2) hz hx).not_ge he

def run : List Summary → ℕ → Summary
  | [],_ => ⟨0,0,0⟩
  | x::xs, z =>
    let n := z &&& 1073741823
    let y := run xs (z >>> 30)
    if n = 0 then y else ⟨max x.top y.top,n*x.mass+y.mass,n*x.code+y.code⟩

theorem run_supported {z : ℕ → ℚ} {vs : List Summary}
    (h : ∀ v ∈ vs, Summary.supported z v) (weights : ℕ) :
    Summary.supported z (run vs weights) := by
  induction vs generalizing weights with
  | nil => exact ⟨0,rfl,by simp⟩
  | cons v vs ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨a,rfl,ha⟩ := h.1
    have hr := ih h.2 (weights >>> 30)
    simp only [run]
    split
    · exact hr
    · obtain ⟨b,hb,hb'⟩ := hr
      let n := weights &&& 1073741823
      refine ⟨(n:ℤ) • a + b,?_,?_⟩
      · change summarize (.add (.scale (n:ℤ) a) b) = _
        rw [summarize,summarize,hb,abs_of_nonneg (Int.natCast_nonneg n)]
      · rw [Expr.eval_add,Expr.eval_mul,Int.cast_natCast]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ha) hb'

/-- For a fixed scale, only the threshold rows vary across the box cases. -/
def sharedKey : Key → Key
  | .xBand _ => .fixW
  | .yBand _ => .fixZ
  | k => k

def shared (s : Scales.Row) (ks : List Key) : List Summary :=
  ks.map (fun k => summarize (expression ⟨s,0,0⟩ (sharedKey k)))

def patch (s : Case) (ks : List Key) : List Summary :=
  ks.map (fun k => summarize (expression s k))

theorem shared_eq (s : Case) (k : Key) :
    expression ⟨s.row,0,0⟩ (sharedKey k) = expression s (sharedKey k) := by cases k <;> rfl

def verifyOne (s : Case) (ks ps : List Key) (w : ℕ) : Bool :=
  (run (patch s ps ++ shared s.row ks) w).valid

theorem verifyOne_sound {s : Case} {ks ps : List Key} {w : ℕ}
    (hw : verifyOne s ks ps w = true) : ¬ ∃ z, Feasible s z := by
  rintro ⟨z,h0,hz,hk⟩
  refine Summary.reject hw (run_supported ?_ w) h0 hz
  intro v hv
  rcases List.mem_append.mp hv with h|h
  · rcases List.mem_map.mp h with ⟨k,_,rfl⟩
    exact ⟨_,rfl,hk k⟩
  · rcases List.mem_map.mp h with ⟨k,_,rfl⟩
    rw [shared_eq]
    exact ⟨_,rfl,hk (sharedKey k)⟩

def each (f : Fin 5 → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4

theorem each_iff {f : Fin 5 → Bool} (h : each f = true) (b : Fin 5) : f b = true := by
  simp only [each,Bool.and_eq_true] at h
  have hb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 := by omega
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact h.1.1.1.1
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

def verifyScale (s : Scales.Row) (ks ps : List Key) (ws : List ℕ) : Bool :=
  let base := shared s ks
  each fun yb => each fun xb =>
    (run (patch ⟨s,xb,yb⟩ ps ++ base) (ws[xb.val+5*yb.val]?.getD 0)).valid

def Excluded (s : Scales.Row) : Prop :=
  ∀ xb yb, ¬ ∃ z, Feasible ⟨s,xb,yb⟩ z

theorem excluded_of_check {s : Scales.Row} {ks ps : List Key} {ws : List ℕ}
    (h : verifyScale s ks ps ws = true) : Excluded s :=
  by
    change (each fun yb => each fun xb =>
      verifyOne ⟨s,xb,yb⟩ ks ps (ws[xb.val+5*yb.val]?.getD 0)) = true at h
    exact fun xb yb => verifyOne_sound (each_iff (each_iff h yb) xb)

end ATSP.Certificate.Tour.Table
