module

public import Diameter.PerimeterKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter

open Real Set

private theorem sin_sub_mul_cos_nonneg {x : ℝ} (hx : x ∈ Icc 0 (π / 2)) :
    0 ≤ sin x - x * cos x := by
  have hd (t : ℝ) : HasDerivAt (fun v => sin v - v * cos v) (t * sin t) t := by
    exact ((hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cos t))).congr_deriv
      (by ring)
  obtain ⟨t, ht, he⟩ := mean_value hx.1 (fun t _ => hd t)
  have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [hx.2, ht.2, pi_pos])
  have h₁ := (mul_nonneg (mul_nonneg ht.1 hs) (sub_nonneg.mpr hx.1)).trans_eq he.symm
  simpa using h₁

theorem cot_first {x : ℝ} (hx : x ∈ Icc 0 (π / 2)) :
    x * cos x ≤ (1 - x ^ 2 / 3) * sin x := by
  let f (v : ℝ) := (1 - v ^ 2 / 3) * sin v - v * cos v
  have hd (t : ℝ) : HasDerivAt f (t / 3 * (sin t - t * cos t)) t := by
    have ht := hasDerivAt_id' t
    refine (((((ht.pow 2).div_const 3).const_sub 1).mul (hasDerivAt_sin t)).sub
      (ht.mul (hasDerivAt_cos t))).congr_deriv ?_
    simp only [Pi.pow_apply]
    ring
  obtain ⟨t, ht, he⟩ := mean_value hx.1 (fun t _ => hd t)
  have hm := mul_nonneg (mul_nonneg (div_nonneg ht.1 (by norm_num : (0:ℝ) ≤ 3))
    (sin_sub_mul_cos_nonneg ⟨ht.1, ht.2.trans hx.2⟩)) (sub_nonneg.mpr hx.1)
  have h₁ : 0 ≤ f x - f 0 := he.symm ▸ hm
  simpa [f, sub_nonneg] using h₁

private theorem cot_deriv_estimate {x : ℝ} (hx : x ∈ Icc 0 (π / 2)) :
    (2 * x / 3 + 4 * x ^ 3 / 45) * sin x ^ 2 ≤ x - sin x * cos x := by
  let f (v : ℝ) := v - sin v * cos v - (2 * v / 3 + 4 * v ^ 3 / 45) * sin v ^ 2
  have hd (t : ℝ) : HasDerivAt f
      (4 / 3 * sin t * ((1 - t ^ 2 / 5) * sin t - (1 + 2 * t ^ 2 / 15) * (t * cos t))) t := by
    have ht := hasDerivAt_id' t
    have hs := hasDerivAt_sin t
    have hc := hasDerivAt_cos t
    have h₁ := ((ht.const_mul 2).div_const 3).add (((ht.pow 3).const_mul 4).div_const 45)
    refine ((ht.sub (hs.mul hc)).sub (h₁.mul (hs.pow 2))).congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply]
    linear_combination -(sin_sq_add_cos_sq t)
  obtain ⟨t, ht, he⟩ := mean_value hx.1 (fun t _ => hd t)
  have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [hx.2, ht.2, pi_pos])
  have ht' : t ∈ Icc 0 (π / 2) := ⟨ht.1, ht.2.trans hx.2⟩
  have h₁ := mul_le_mul_of_nonneg_left (cot_first ht')
    (show 0 ≤ 1 + 2 * t ^ 2 / 15 by positivity)
  have h₂ : 0 ≤ (1 - t ^ 2 / 5) * sin t - (1 + 2 * t ^ 2 / 15) * (t * cos t) := by
    nlinarith [mul_nonneg (pow_nonneg ht.1 4) hs]
  have h₃ : 0 ≤ f x - f 0 := he.symm ▸ mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hs) h₂) (sub_nonneg.mpr hx.1)
  simpa [f, sub_nonneg] using h₃

/-- The denominator comparison follows from a derivative inequality on a quadrant.
    No expansion of cotangent near its pole is needed. -/
theorem cot_difference {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hx : x ≤ π / 2) :
    (x ^ 2 - a ^ 2) * (1 + x ^ 2 / 15) / 3 ≤
      a * cos a / sin a - x * cos x / sin x := by
  let f (v : ℝ) := -(v * cos v / sin v) - (v ^ 2 / 3 + v ^ 4 / 45)
  have hs (t : ℝ) (ht : t ∈ Icc a x) : 0 < sin t :=
    sin_pos_of_pos_of_lt_pi (ha.trans_le ht.1) (by linarith [ht.2, pi_pos])
  have hd (t : ℝ) (ht : t ∈ Icc a x) : HasDerivAt f
      ((t - sin t * cos t) / sin t ^ 2 - (2 * t / 3 + 4 * t ^ 3 / 45)) t := by
    have hi := hasDerivAt_id' t
    have h₁ := ((hi.mul (hasDerivAt_cos t)).fun_div (hasDerivAt_sin t) (hs t ht).ne').neg
    refine (h₁.sub (((hi.pow 2).div_const 3).add ((hi.pow 4).div_const 45))).congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [← neg_div]
    congr 1
    · congr 1
      linear_combination t * (sin_sq_add_cos_sq t)
    · ring
  obtain ⟨t, ht, he⟩ := mean_value hax hd
  have hp := cot_deriv_estimate (show t ∈ Icc 0 (π / 2) from
    ⟨ha.le.trans ht.1, ht.2.trans hx⟩)
  have hg := sub_nonneg.mpr ((le_div_iff₀ (sq_pos_of_pos (hs t ht))).mpr hp)
  have hh : 0 ≤ f x - f a := he.symm ▸ mul_nonneg hg (sub_nonneg.mpr hax)
  have hsq := (sq_le_sq₀ ha.le (ha.le.trans hax)).mpr hax
  unfold f at hh
  linarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg a)]

/-- Sine-mass lower bound in a form used by the polynomial comparison. -/
theorem splitZ_lower {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (hk' : k ≤ n / 2) :
    sin (angle n k) * ((angle n k ^ 2 - angle n 1 ^ 2) * (1 + angle n k ^ 2 / 15) / 3) ≤
      2 * angle n 1 * splitZ n k := by
  have h₁ := angle_pos (n := n) (by decide : 0 < 1)
  have h₂ := sin_angle_pos (by decide : 0 < 1) (hk.trans hk')
  have h₃ := sin_angle_pos hk hk'
  have ha : angle n 1 ≤ angle n k := by
    have hk₁ : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [angle_mul n k]
    exact le_mul_of_one_le_left h₁.le hk₁
  have he := mul_le_mul_of_nonneg_left (cot_difference h₁ ha (angle_le hk')) h₃.le
  refine he.trans_eq ?_
  field_simp
  have hm := splitZ_identity n k hk
  have hangle := angle_mul n k
  linear_combination -(angle n 1) * hm - sin (angle n 1) * cos (angle n k) * hangle

end Erdos1045.Perimeter
