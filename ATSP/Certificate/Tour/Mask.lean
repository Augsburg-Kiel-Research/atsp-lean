/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Packed
import Mathlib.Tactic.Ring

/-!
# Summing all negative coefficients with a binary mask

Each digit occupies 200 bits. For a signed coefficient c with |c| < 2¹⁹⁰,
bit 190 of 2¹⁹⁰-c is set exactly when c ≤ 0. Keep just the lower 190 bits
of these marked digits and reduce modulo 2²⁰⁰-1. The sum of at most 308
such amounts cannot wrap around this modulus.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Expr.Mask

def width : ℕ := 2^200
def mark : ℕ := 2^190

def fill : ℕ → ℕ
  | 0 => 0
  | d+1 => mark + width * fill d

def keep (d x : ℕ) : ℕ := x &&& ((mark-1)*((x &&& fill d)/mark))

private theorem split {k a c : ℕ} (b d : ℕ) (ha : a < 2^k) (hc : c < 2^k) :
    (a + 2^k*b &&& c + 2^k*d) = (a &&& c) + 2^k*(b &&& d) := by
  have hp : 0 < 2^k := Nat.two_pow_pos k
  conv => lhs; rw [← Nat.mod_add_div (a+2^k*b &&& c+2^k*d) (2^k)]
  rw [Nat.and_mod_two_pow,Nat.and_div_two_pow,
    Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc,
    Nat.add_mul_div_left _ _ hp,Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hc,zero_add,zero_add]

private theorem marked {x : ℕ} (hx : x < 2*mark) :
    (x &&& ((mark-1)*((x &&& mark)/mark))) = x-mark := by
  rcases lt_or_ge x mark with h|h
  · have hm : x &&& mark = 0 := by
      have hh := Nat.and_mod_two_pow (a := x) (b := mark) (n := 190)
      change (x &&& mark) % mark = x % mark &&& mark % mark at hh
      rwa [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left h),Nat.mod_self,Nat.and_zero] at hh
    rw [hm,Nat.zero_div,mul_zero,Nat.and_zero,Nat.sub_eq_zero_of_le h.le]
  · have hh : x &&& mark = mark := by
      have hs := split (k := 190) (a := x-mark) (c := 0) 1 1 (by change x-mark < mark; omega)
        (Nat.two_pow_pos _)
      change (x-mark+mark*1 &&& 0+mark*1) = (x-mark &&& 0)+mark*(1 &&& 1) at hs
      simpa only [mul_one,zero_add,Nat.sub_add_cancel h,Nat.and_zero,Nat.and_self] using hs
    rw [hh,Nat.div_self (by decide +kernel : 0 < mark),mul_one]
    rw [show (x &&& mark-1) = x % mark from Nat.and_two_pow_sub_one_eq_mod x 190]
    have hx' : x = x-mark + mark*1 := by omega
    conv => lhs; rw [hx',Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : x-mark < mark)]

private theorem fill_div (d : ℕ) : mark ∣ fill d := by
  induction d with
  | zero => exact Nat.dvd_zero _
  | succ d ih => exact Nat.dvd_add (Nat.dvd_refl _) (Nat.dvd_mul_left_of_dvd ih _)

theorem keep_step {x : ℕ} (y d : ℕ) (hx : x < 2*mark) :
    keep (d+1) (x+width*y) = (x-mark) + width*keep d y := by
  have hx' : x < width := hx.trans (by decide +kernel)
  have hc : mark < width := by decide +kernel
  have hd : mark ∣ (y &&& fill d) := by
    apply Nat.dvd_of_mod_eq_zero
    unfold mark
    rw [Nat.and_mod_two_pow,Nat.mod_eq_zero_of_dvd (show 2^190 ∣ fill d from fill_div d),Nat.and_zero]
  have hm : (x &&& mark) / mark ≤ 1 := by
    have := Nat.div_le_div_right (Nat.and_le_right (n := x) (m := mark)) (c := mark)
    rwa [Nat.div_self (by decide +kernel : 0 < mark)] at this
  have hm' : (mark-1)*((x &&& mark)/mark) < width := by
    have ha := Nat.mul_le_mul_left (mark-1) hm
    omega
  unfold keep
  have hh : (x &&& mark) + width*(y &&& fill d) =
      (x &&& mark) + mark*(width*((y &&& fill d)/mark)) := by
    rw [mul_left_comm mark width, Nat.mul_div_cancel' hd]
  have splitW {a b : ℕ} (u v : ℕ) (ha : a < width) (hb : b < width) :
      (a+width*u &&& b+width*v) = (a &&& b) + width*(u &&& v) :=
    split (k := 200) u v ha hb
  rw [fill,splitW y (fill d) hx' hc,hh,Nat.add_mul_div_left _ _ (by decide +kernel : 0 < mark),
    mul_add, mul_left_comm (mark-1) width, splitW _ _ hx' hm',marked hx]


private theorem no_wrap {a t : ℕ} (h : a+t%(width-1) < width-1) :
    (a+width*t)%(width-1) = a+t%(width-1) := by
  have he : a+width*t = a+t+(width-1)*t := by
    calc
      _ = a+(1+(width-1))*t := by rw [show 1+(width-1) = width by decide +kernel]
      _ = _ := by rw [add_mul,one_mul,add_assoc]
  rw [he,Nat.add_mul_mod_self_left,← Nat.add_mod_mod, Nat.mod_eq_of_lt h]

private theorem beyond {u : Expr} {n : ℕ} (ht : u.top < n) :
    u.encode n = 0 := by
  induction u with
  | var j => exact ite_eq_right (not_le.mpr ht)
  | add v w hv hw =>
    rw [top,max_lt_iff] at ht
    rw [encode,hv ht.1,hw ht.2,add_zero]
  | scale k v hv => rw [encode,hv ht,mul_zero]

def shifted (d : ℕ) (z : ℤ) := ((fill d:ℤ)-z).toNat

def losses (d : ℕ) (z : ℤ) := keep d (shifted d z) % (width-1)

private theorem loss_bounds {u : Expr} (hu : u.mass < mark)
    (n d : ℕ) (hd : d ≤ 308) (ht : u.top < n+d) :
    0 ≤ (fill d:ℤ)-u.encode n ∧ losses d (u.encode n) ≤ d*mark ∧
      (losses d (u.encode n) : ℤ) = -lower d (u.encode n) := by
  induction d generalizing n with
  | zero =>
    rw [beyond (n := n) ht]
    simp [losses,keep,fill,shifted,lower]
  | succ d ih =>
    obtain ⟨hl,hh,he⟩ := ih (n+1) (by omega) (by omega)
    have hf : (fill d:ℤ)-u.encode (n+1) = (shifted d (u.encode (n+1)) : ℤ) :=
      (Int.toNat_of_nonneg hl).symm
    obtain ⟨cl,ch⟩ := abs_lt.mp ((u.coeff_abs n).trans_lt hu)
    let a := ((mark:ℤ)-u.coeff n).toNat
    have ha : (a:ℤ) = mark-u.coeff n := Int.toNat_of_nonneg (by omega)
    have ha' : a < 2*mark := by omega
    let y := shifted d (u.encode (n+1))
    have hg : (fill (d+1):ℤ)-u.encode n = ((a+width*y:ℕ):ℤ) := by
      rw [fill,Nat.cast_add,Nat.cast_mul,encode_step,Nat.cast_add,Nat.cast_mul,ha]
      change _ = _ + (width:ℤ)*(shifted d (u.encode (n+1)) : ℤ)
      rw [← hf, show (width:ℤ) = base by decide +kernel]
      ring
    have hsum : a-mark + keep d y % (width-1) ≤ (d+1)*mark := by
      have hh' : keep d y % (width-1) ≤ d*mark := hh
      rw [Nat.succ_mul]
      omega
    have hmax : (d+1)*mark < width-1 :=
      (Nat.mul_le_mul_right mark hd).trans_lt (by decide +kernel)
    have hrec : losses (d+1) (u.encode n) = a-mark + losses d (u.encode (n+1)) := by
      unfold losses
      have hz : shifted (d+1) (u.encode n) = a+width*y := by
        rw [shifted,hg,Int.toNat_natCast]
      rw [hz,keep_step y d ha',no_wrap (hsum.trans_lt hmax)]
    rw [hg,hrec]
    have hm : u.mass < pad := hu.trans (by decide +kernel : (mark:ℤ) < pad)
    refine ⟨Int.natCast_nonneg _,hsum,?_⟩
    rw [lower,(decode hm n).1,(decode hm n).2,Nat.cast_add,he]
    omega

def positive (z : ℤ) : Bool := decide ((losses 308 (rest z):ℤ) < digit z)

theorem correct {u : Expr} (ht : u.top ≤ 308) (hm : u.mass < mark)
    (h : positive (u.encode 0) = true) : u.test 308 = true := by
  have hd : u.mass < pad := hm.trans (by decide +kernel : (mark:ℤ) < pad)
  rw [positive,decide_eq_true_eq,(decode hd 0).2] at h
  have hh := (loss_bounds hm 1 308 le_rfl (by omega)).2.2
  rw [hh] at h
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, minimum,(decode hd 0).2]
  exact ⟨⟨ht,hd⟩,neg_lt_iff_pos_add.mp h⟩

end ATSP.Certificate.Tour.Expr.Mask
