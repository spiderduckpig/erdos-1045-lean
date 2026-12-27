module

public import Diameter.ProjectionDirichlet

/-!
# Bounds on the Dirichlet kernel at the quarter cutoff
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection.Bridge

open Real Finset Perimeter OddCase

variable {n l : ℕ}

theorem quarter_low (n : ℕ) : (n:ℝ)-3 ≤ 4 * ((n/4:ℕ):ℝ) := by
  have h : (n:ℝ) ≤ 4 * ((n/4:ℕ):ℝ) + 3 := by
    exact_mod_cast (show n ≤ 4*(n/4)+3 by omega)
  linarith

theorem quarter_high (n : ℕ) : 4 * ((n/4:ℕ):ℝ) ≤ n := by
  exact_mod_cast (show 4*(n/4) ≤ n by omega)

theorem cutoff_lt (hn : 4 ≤ n) : 2*(n/4) < n := by omega

variable [NeZero n]

omit [NeZero n] in
theorem angle_mono {i j : ℕ} (h : i ≤ j) : angle n i ≤ angle n j :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h) pi_pos.le)
    (Nat.cast_nonneg _)

theorem grid_mono {i j : ℕ} (hi : 0 < i) (hj : j ≤ n/2) (h : i ≤ j) :
    sin (angle n i) ≤ sin (angle n j) :=
  sin_le_sin_of_le_of_le_pi_div_two (by linarith [angle_pos (n := n) hi, pi_pos])
    (angle_le hj) (angle_mono h)

omit [NeZero n] in
theorem short_angle (hn : 1024 ≤ n) (hl : l ≤ 6) : angle n l ≤ 0.019 := by
  have hn' : 1024 ≤ (n:ℝ) := by exact_mod_cast hn
  refine (angle_mono hl).trans ?_
  rw [angle, div_le_iff₀ (by linarith : (0:ℝ) < n)]
  push_cast
  linarith only [hn', pi_lt_d4]

theorem small_sine (hn : 1024 ≤ n) (hl : 0 < l) (hl' : l ≤ 6) :
    3.139 * l ≤ n * sin (angle n l) := by
  have hx := angle_pos (n := n) hl
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hs : 0.9999 * angle n l ≤ sin (angle n l) := by
    have hsq := pow_le_pow_left₀ hx.le (short_angle hn hl') 2
    linarith only [sin_ge_sub_cube hx.le, hx, mul_le_mul_of_nonneg_right hsq hx.le]
  have hm := mul_le_mul_of_nonneg_left hs hn₀.le
  rw [mul_left_comm, angle, mul_div_cancel₀ _ hn₀.ne'] at hm
  refine le_trans ?_ hm
  have hnL : 0 ≤ (l : ℝ) := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_right pi_gt_d2.le hnL, hnL]

theorem dir_abs (hl : 0 < l) (hl' : l ≤ n/2) (k : ℕ) :
    |dir n k l| ≤ 1 / sin (angle n l) := by
  rw [dir, abs_div, abs_of_pos (sin_angle_pos hl hl')]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) (sin_angle_pos hl hl').le

theorem short_dir_abs (hn : 1024 ≤ n) (hl : 0 < l) (hl' : l ≤ 6)
    {c : ℝ} (hc : 0 ≤ c) (hc' : 1 ≤ c * (3.139 * l)) :
    |dir n (n/4) l| ≤ c*n := by
  have h := sin_angle_pos (n := n) hl (by omega)
  refine (dir_abs hl (by omega) _).trans ((div_le_iff₀ h).mpr ?_)
  rw [mul_assoc]
  exact hc'.trans (mul_le_mul_of_nonneg_left (small_sine hn hl hl') hc)

def shift (n l : ℕ) : ℝ :=
  (2 * ((n/4:ℕ):ℝ) + 1 - (n:ℝ)/2) * angle n l

theorem shift_le (n : ℕ) [NeZero n] {l : ℕ} (hl : 0 < l) :
    |shift n l| ≤ angle n l := by
  unfold shift
  rw [abs_mul, abs_of_pos (angle_pos hl)]
  exact mul_le_of_le_one_left (angle_pos hl).le
    (abs_le.mpr ⟨by linarith [quarter_low n], by linarith [quarter_high n]⟩)

theorem shift_eq (n l : ℕ) [NeZero n] :
    (2*((n/4:ℕ):ℝ)+1) * angle n l = shift n l + l * π / 2 := by
  have hn : (n:ℝ) ≠ 0 := NeZero.ne _
  unfold shift angle
  field_simp
  ring

theorem dir_even (hl : 0 < l) (hl' : l ≤ n/2) (he : Even l) :
    |dir n (n/4) l| ≤ 1 := by
  have hx := sin_angle_pos hl hl'
  rw [dir, shift_eq, abs_div, abs_of_pos hx, div_le_iff₀ hx, one_mul]
  have ht : |sin (shift n l)| ≤ sin (angle n l) := by
    have ha := shift_le n hl
    have hb := sin_le_sin_of_le_of_le_pi_div_two
      (show -(π/2) ≤ |shift n l| by linarith [pi_pos, abs_nonneg (shift n l)])
      (angle_le hl') ha
    rcases le_total 0 (shift n l) with h | h
    · rw [abs_of_nonneg h] at hb
      rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h
        (by linarith [le_abs_self (shift n l), angle_le hl', pi_pos]))]
      exact hb
    · rw [abs_of_nonpos h, sin_neg] at hb
      exact abs_le.mpr ⟨by linarith, (sin_nonpos_of_nonpos_of_neg_pi_le h
        (by linarith [neg_le_abs (shift n l), angle_le hl', pi_pos])).trans hx.le⟩
  obtain ⟨q, rfl⟩ := he
  rw [show ((q+q:ℕ):ℝ)*π/2 = q*π by push_cast; ring, sin_add_nat_mul_pi, abs_mul]
  simpa using ht

theorem dir_one_lower (hn : 1024 ≤ n) : 0.318 * n ≤ dir n (n/4) 1 := by
  have hx := sin_angle_pos (n := n) (show 0 < 1 by decide) (by omega)
  rw [dir, shift_eq, Nat.cast_one, one_mul, sin_add, sin_pi_div_two, cos_pi_div_two,
    mul_zero, mul_one, zero_add, le_div_iff₀ hx]
  have ht := pow_le_pow_left₀ (abs_nonneg _)
    ((shift_le n (by decide : 0 < 1)).trans (short_angle hn (by decide))) 2
  rw [sq_abs] at ht
  have h₁ := mul_le_mul_of_nonneg_left (Real.sin_le (angle_pos (n := n)
    (show 0 < 1 by decide)).le) (Nat.cast_nonneg (α := ℝ) n)
  have hn₀ : (n:ℝ) ≠ 0 := NeZero.ne _
  conv_rhs at h₁ => rw [angle, Nat.cast_one, mul_one, mul_div_cancel₀ _ hn₀]
  linarith only [ht, Real.one_sub_sq_div_two_le_cos (x := shift n 1), h₁, pi_lt_d4]

end Erdos1045.Projection.Bridge
