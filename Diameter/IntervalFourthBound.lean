module

public import Diameter.Defs
public import Diameter.IntervalFourthDefs

@[expose] public section

namespace Erdos1045.Filters.ChordFourth

def lower (u : XY) : ℤ := (max 0 (|u.x|-2))^2 + (max 0 (|u.y|-2))^2

def upper (u : XY) (n : ℕ) : ℤ := (|u.x|+4*(n:ℤ))^2 + (|u.y|+4*(n:ℤ))^2

def R : ℤ := 1000000000000

def price (u v : XY) (n : ℕ) : ℤ := (upper u n ^ 2 * R) / lower v ^ 2 + 1

variable {p q : ℝ} {x y : ℤ}

theorem close.sub {r t : ℝ} (hp : close x p r) (hq : close y q t) :
    close (x-y) (p-q) (r+t) := by
  rw [close, Int.cast_sub, sub_mul, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hp hq)

theorem close.lower (h : close x p 2) :
    ((max 0 (|x|-2) : ℤ) : ℝ)^2 ≤ (p*S)^2 := by
  rw [Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_abs, Int.cast_ofNat,
    sq_le_sq, abs_of_nonneg (le_max_left _ _)]
  refine max_le (abs_nonneg _) ?_
  have ha := abs_sub_abs_le_abs_sub (x:ℝ) (p*S)
  rw [abs_sub_comm] at ha
  unfold close at h
  linarith only [h,ha]

theorem close.upper {r : ℝ} {n : ℕ} (h : close x p r) (hr : r ≤ 4 * (n:ℝ)) :
    (p*S)^2 ≤ (((|x|+4*(n:ℤ) : ℤ) : ℝ))^2 := by
  rw [Int.cast_add, Int.cast_mul, Int.cast_abs, Int.cast_ofNat, Int.cast_natCast,
    sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ |(x:ℝ)|+4*n)]
  have ha := abs_sub_abs_le_abs_sub (p*S) (x:ℝ)
  unfold close at h
  linarith only [h,ha,hr]

theorem XY.Near.sub {u v : XY} {z w : ℂ} {r t : ℝ} (hz : u.Near z r) (hw : v.Near w t) :
    (u-v).Near (z-w) (r+t) :=
  ⟨hz.1.sub hw.1, hz.2.sub hw.2⟩

theorem norm_form (z : ℂ) : (S:ℝ)^2 * ‖z‖^2 = (z.re * S)^2 + (z.im * S)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem XY.Near.lower {u : XY} {z : ℂ} (hz : u.Near z 2) :
    (lower u:ℝ) ≤ (S:ℝ)^2 * ‖z‖^2 := by
  rw [norm_form, ChordFourth.lower, Int.cast_add, Int.cast_pow, Int.cast_pow]
  exact add_le_add hz.1.lower hz.2.lower

theorem XY.Near.upper {u : XY} {z : ℂ} {r : ℝ} {n : ℕ} (hz : u.Near z r) (hr : r ≤ 4 * (n:ℝ)) :
    (S:ℝ)^2 * ‖z‖^2 ≤ (upper u n:ℝ) := by
  rw [norm_form, ChordFourth.upper, Int.cast_add, Int.cast_pow, Int.cast_pow]
  exact add_le_add (hz.1.upper hr) (hz.2.upper hr)

theorem price_bound {n : ℕ} {u v : XY} {z w : ℂ} {r : ℝ}
    (hz : u.Near z r) (hr : r ≤ 4 * (n:ℝ)) (hw : v.Near w 2) (hd : 0 < lower v) :
    ‖z/w‖ ^ 4 * (R:ℝ) ≤ (price u v n:ℝ) := by
  have hs : (0:ℝ) < S := by norm_num [S]
  have hR : (0:ℝ) < R := by norm_num [R]
  have hD : (0:ℝ) < lower v := by exact_mod_cast hd
  have hu := hz.upper hr
  have hl := hw.lower
  have hw' : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (by
    intro he
    rw [← he, zero_pow (by decide), mul_zero] at hl
    exact hD.not_ge hl)
  have ha : (upper u n:ℝ)^2 * (R:ℝ) ≤ (price u v n:ℝ) * (lower v:ℝ)^2 := by
    have hd₂ : 0 < lower v ^ (2:ℕ) := by positivity
    have hh : upper u n ^ (2:ℕ) * R ≤ price u v n * lower v ^ (2:ℕ) :=
      (Int.lt_ediv_add_one_mul_self (upper u n ^ (2:ℕ) * R) hd₂).le
    exact_mod_cast hh
  have hc : ‖z/w‖^2 * (lower v:ℝ) ≤ (upper u n:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hl (sq_nonneg ‖z/w‖)).trans ?_
    rw [norm_div, div_pow, show ‖z‖^2 / ‖w‖^2 * ((S:ℝ)^2 * ‖w‖^2) = (S:ℝ)^2 * ‖z‖^2 by
      field_simp]
    exact hu
  have hc₂ := pow_le_pow_left₀ (by positivity : 0 ≤ ‖z/w‖^2 * (lower v:ℝ)) hc 2
  apply (mul_le_mul_iff_left₀ (pow_pos hD 2)).mp
  rw [show ‖z/w‖^4 * (R:ℝ) * (lower v:ℝ)^2 =
    (‖z/w‖^2 * (lower v:ℝ))^2 * (R:ℝ) by ring]
  exact (mul_le_mul_of_nonneg_right hc₂ hR.le).trans ha

end Erdos1045.Filters.ChordFourth
