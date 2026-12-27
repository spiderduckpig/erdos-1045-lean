module

public import Diameter.ProjectionBridge

/-!
# Uniform sine and mass estimates from order 256
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection.Bridge

open Real Finset Perimeter OddCase

variable {n l : ℕ} [NeZero n]

omit [NeZero n] in
theorem short_angle_mid (hn : 256 ≤ n) (hl : l ≤ 6) : angle n l ≤ 0.074 := by
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  refine (angle_mono hl).trans ?_
  rw [angle, div_le_iff₀ (by linarith : (0:ℝ) < n)]
  push_cast
  linarith only [hn', pi_lt_d4]

theorem small_sine_mid (hn : 256 ≤ n) (hl : 0 < l) (hl' : l ≤ 6) :
    3.137 * l ≤ n * sin (angle n l) := by
  have hx := angle_pos (n := n) hl
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hs : 0.999 * angle n l ≤ sin (angle n l) := by
    have hsq := pow_le_pow_left₀ hx.le (short_angle_mid hn hl') 2
    linarith only [sin_ge_sub_cube hx.le, hx, mul_le_mul_of_nonneg_right hsq hx.le]
  have hm := mul_le_mul_of_nonneg_left hs hn₀.le
  rw [mul_left_comm, angle, mul_div_cancel₀ _ hn₀.ne'] at hm
  refine le_trans ?_ hm
  have hnL : 0 ≤ (l : ℝ) := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_right pi_gt_d4.le hnL, hnL]

theorem short_dir_abs_mid (hn : 256 ≤ n) (hl : 0 < l) (hl' : l ≤ 6)
    {c : ℝ} (hc : 0 ≤ c) (hc' : 1 ≤ c * (3.137 * l)) :
    |dir n (n/4) l| ≤ c*n := by
  have h := sin_angle_pos (n := n) hl (by omega)
  refine (dir_abs hl (by omega) _).trans ((div_le_iff₀ h).mpr ?_)
  rw [mul_assoc]
  exact hc'.trans (mul_le_mul_of_nonneg_left (small_sine_mid hn hl hl') hc)

theorem dir_one_lower_mid (hn : 256 ≤ n) : 0.318 * n ≤ dir n (n/4) 1 := by
  have hx := sin_angle_pos (n := n) (show 0 < 1 by decide) (by omega)
  rw [dir, shift_eq, Nat.cast_one, one_mul, sin_add, sin_pi_div_two, cos_pi_div_two,
    mul_zero, mul_one, zero_add, le_div_iff₀ hx]
  have hx' : angle n 1 ≤ 0.013 := by
    have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
    rw [angle, Nat.cast_one, mul_one, div_le_iff₀ (by linarith : (0:ℝ) < n)]
    linarith only [hn', pi_lt_d4]
  have ht := pow_le_pow_left₀ (abs_nonneg _)
    ((shift_le n (by decide : 0 < 1)).trans hx') 2
  rw [sq_abs] at ht
  have h₁ := mul_le_mul_of_nonneg_left (Real.sin_le (angle_pos (n := n)
    (show 0 < 1 by decide)).le) (Nat.cast_nonneg (α := ℝ) n)
  have hn₀ : (n:ℝ) ≠ 0 := NeZero.ne _
  conv_rhs at h₁ => rw [angle, Nat.cast_one, mul_one, mul_div_cancel₀ _ hn₀]
  linarith only [ht, Real.one_sub_sq_div_two_le_cos (x := shift n 1), h₁, pi_lt_d4]

theorem cc_quarter_mid (hn : 256 ≤ n) : cc n (n/4) ≤ 1.019 := by
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  let x := π / 4 - angle n (n/4)
  have hx : 0 ≤ x := by
    rw [show x = π / 4 - angle n (n/4) by rfl, sub_nonneg, angle, div_le_iff₀ hn₀]
    linarith only [mul_le_mul_of_nonneg_left (quarter_high n) pi_pos.le]
  have hx' : x ≤ 0.00921 := by
    unfold x angle
    rw [sub_le_comm, le_div_iff₀ hn₀]
    linarith only [mul_le_mul_of_nonneg_left (quarter_low n) pi_pos.le, hn', pi_lt_d4]
  have hs := (sin_le hx).trans hx'
  have hc : 0.999 ≤ cos x := by
    linarith only [one_sub_sq_div_two_le_cos (x := x), pow_le_pow_left₀ hx hx' 2]
  have hs₀ := sin_angle_pos (n := n) (by omega : 0 < n/4) (by omega)
  rw [cc, div_le_iff₀ hs₀, show angle n (n/4) = π/4 - x by unfold x; ring,
    sin_sub, cos_sub, sin_pi_div_four, cos_pi_div_four]
  have he : cos x + sin x ≤ 1.019 * (cos x - sin x) := by linarith
  linarith only [mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg 2)]

theorem tail_invsq_mid (hn : 256 ≤ n) :
    ∑ j ∈ Ioc (n/4) (n/2), weight n j * invsq n j ≤ 0.325 * n := by
  have hx : 0 < n/4 := by omega
  have hm : 0 < n/2 := by omega
  have h₁ := invsq_sum (n := n) hx (m := n/2) (by omega) le_rfl
  have h₂ := cc_quarter_mid hn
  have h₃ := cc_nonneg (n := n) hm le_rfl
  have h₄ := small_sine_mid hn (show 0 < 1 by decide) (by decide)
  rw [Nat.cast_one, mul_one] at h₄
  refine le_trans (b := ∑ j ∈ Ioc (n/4) (n/2), invsq n j) (sum_le_sum ?_) ?_
  · intro j _
    have hp : 0 ≤ invsq n j := by unfold invsq; positivity
    exact mul_le_of_le_one_left hp (by unfold weight; split <;> norm_num)
  · apply le_of_mul_le_mul_right _ (sin_angle_pos (show 0 < 1 by decide) (by omega : 1 ≤ n/2))
    linarith only [h₁,h₂,h₃,h₄]

theorem tail_mass_mid (hn : 256 ≤ n) :
    ∑ j ∈ Ioc (n/4) (n/2), weight n j * mult n j ≤ 0.7015 * n := by
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  simp only [mult, mul_add, sum_add_distrib, ← sum_mul]
  rw [tail_count (by omega : 2 ≤ n) (cutoff_lt (by omega : 4 ≤ n))]
  linarith only [tail_invsq_mid hn, quarter_low n, hn']

end Erdos1045.Projection.Bridge
