/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.LayerSize

/-!
# Counting oracle slots, generated records and state checks

There is one potential tour call per leaf construction, one new record per
candidate, and a scan of all candidates for each state. A scan includes at
most one cost comparison per record. These are counts of the combinatorial
operations, independent of the bit costs of rational arithmetic.
-/

@[expose] public section
namespace ATSP.Reduction

def recordBound (m b : ℕ) := profileBound m b + (profileBound m b)^2*spliceBound b

def scanBound (m b : ℕ) :=
  profileBound m b + recordBound m b + profileBound m b*recordBound m b

variable {V : Type*} [DecidableEq V]

def scans (keys : List (State V)) (es : List (Entry V)) :=
  keys.length + es.length + keys.length*es.length

def logTable (c : DirectedMetric V) (solve : Finset V → V → List V) (keys : List (State V)) :
    ℕ → List (Entry V) × ℕ
  | 0 =>
    let es := leaves solve keys
    (prune c keys es,scans keys es)
  | n+1 =>
    let old := logTable c solve keys n
    let es := leaves solve keys ++ layer old.1
    (prune c keys es,old.2 + scans keys es)

variable {c : DirectedMetric V} {solve : Finset V → V → List V}
    {l : List V} {n b m : ℕ}

theorem logTable_eq (c : DirectedMetric V) (solve : Finset V → V → List V)
    (keys : List (State V)) (n : ℕ) :
    (logTable c solve keys n).1 = table c solve keys n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [logTable,table,ih]

theorem profile_mono {m' b' : ℕ} (hm : m ≤ m') (hb : b ≤ b') :
    profileBound m b ≤ profileBound m' b' := by
  have hh {a d : ℕ} (h : a ≤ d) : (a^2+1)^b ≤ (d^2+1)^b' :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.pow_le_pow_left h _)) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hb)
  exact Nat.mul_le_mul (hh (Nat.succ_le_succ hm)) (hh hm)

theorem record_mono {m' b' : ℕ} (hm : m ≤ m') (hb : b ≤ b') :
    recordBound m b ≤ recordBound m' b' := by
  have hs := Nat.add_le_add hb hb
  have hp := profile_mono hm hb
  exact Nat.add_le_add hp (Nat.mul_le_mul (Nat.pow_le_pow_left hp _)
    (Nat.mul_le_mul (Nat.factorial_le hs) (Nat.pow_le_pow_right (by decide) hs)))

theorem scans_le {es : List (Entry V)} {b' : ℕ} (hl : l.length ≤ m) (hb : b ≤ b')
    (h : es.length ≤ recordBound l.length b) :
    scans (states l b) es ≤ scanBound m b' := by
  have hc := (states_bound _ _).trans (profile_mono hl hb)
  have he := h.trans (record_mono hl hb)
  exact Nat.add_le_add (Nat.add_le_add hc he) (Nat.mul_le_mul hc he)

theorem logTable_bound {b' : ℕ} (hl : l.length ≤ m) (hb : b ≤ b') :
    (logTable c solve (states l b) n).2 ≤ (n+1)*scanBound m b' := by
  induction n with
  | zero =>
    rw [logTable,Nat.zero_add,one_mul]
    apply scans_le hl hb
    rw [leaves,List.length_map]
    exact (states_bound _ _).trans (Nat.le_add_right _ _)
  | succ n ih =>
    simp only [logTable,logTable_eq]
    rw [Nat.succ_mul]
    exact Nat.add_le_add ih (scans_le hl hb candidate_bound)

variable [Fintype V]

def logStep (c : DirectedMetric V) (solve : Finset V → V → List V)
    (b : ℕ) (s t : V) (xs : List V) : List V × ℕ :=
  let keys := states (full s t xs).visits b
  let z := logTable c solve keys (Fintype.card V)
  (extract s t xs (winner c (Finset.univ,[(s,t)]) z.1),z.2+z.1.length)

def stepBound (n b : ℕ) := (n+1)*scanBound (n+2) b + profileBound (n+2) b

theorem logStep_eq (c : DirectedMetric V) (solve : Finset V → V → List V)
    (b : ℕ) (s t : V) (xs : List V) : (logStep c solve b s t xs).1 = step c solve b s t xs := by
  simp only [logStep,step,logTable_eq]

theorem logStep_bound {b' : ℕ} {s t : V} {xs : List V}
    (h : Hamiltonian s t xs) (hb : b ≤ b') :
    (logStep c solve b s t xs).2 ≤ stepBound (Fintype.card V) b' := by
  have hl : (full s t xs).visits.length ≤ Fintype.card V+2 := by
    simp only [full,Piece.visits,List.length_cons,List.length_append,List.length_nil]
    have := h.2.1.length_le_card
    omega
  simp only [logStep,logTable_eq]
  exact Nat.add_le_add (logTable_bound hl hb)
    (table_length.trans ((states_bound _ _).trans (profile_mono hl hb)))

end ATSP.Reduction
