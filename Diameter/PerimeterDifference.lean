module

public import Diameter.PerimeterBounds

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter.Uniform

open Real

variable {x z p t : ℝ}

def increment (x p : ℝ) : ℝ :=
  0.056110*(18 - 10*p)/(1-p)^2 - 4*0.050711*(4*x)/(1-p) +
  2*0.063410*(4*x)^5 - 6*0.060131*(4*x)^6

theorem increment_lower (hx : 0 ≤ x) (hx' : x ≤ 1/4) (hp : 0 ≤ p) (hp' : p ≤ 1/4) :
    39.47*x^2*profile x ≤ increment x p := by
  have hq : 0 < 1 - p := by linarith
  have h₁ : 18*0.056110 ≤ 0.056110*(18 - 10*p)/(1-p)^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hq)]
    nlinarith
  have h₂ : 4*0.050711*(4*x)/(1-p) ≤ 16*0.050711/3 := by
    rw [div_le_iff₀ hq]
    linarith
  have h₃ := pow_nonneg (by linarith : 0 ≤ 4*x) 5
  have h₄ := pow_le_pow_left₀ (by linarith : 0 ≤ 4*x) (by linarith : 4*x ≤ 1) 6
  have h₅ := mul_le_mul_of_nonneg_left (sub_nonneg.mp (profile_upper hx hx')) (sq_nonneg x)
  have h₆ := pow_le_pow_left₀ hx hx' 2
  unfold increment
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆]

set_option maxHeartbeats 2200000 in
theorem profile_identity (x : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1/2) :
    (1-z^2) * (profile (x*(1-z))/(1-z)^3 - 2*profile x +
      profile (x*(1+z))/(1+z)^3) =
      z^2 * (curvature x + z^2 * increment x (z^2)) := by
  have hm : 0 < 1-z := by linarith
  have hp : 0 < 1+z := by linarith
  have hq : 0 < 1-z^2 := by nlinarith
  unfold increment
  field_simp
  unfold profile curvature
  ring

theorem short_sine_lower (ht : 0 ≤ t) (ht' : t ≤ 1/256) :
    39.47*t^2 ≤ 4 * sin (π*t)^2 := by
  have hs := sin_pi_lower ht (show t ≤ 1/4 by linarith)
  have he : 0.99997 ≤ sineLower t := by
    unfold sineLower
    nlinarith [pow_le_pow_left₀ ht ht' 2, sq_nonneg (t^2)]
  have hh : t * (3.14159*0.99997) ≤ sin (π*t) := by
    refine le_trans ?_ hs
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num)) ht
  linarith only [sq_nonneg t, pow_le_pow_left₀ (by positivity) hh 2]

def solution (x : ℝ) : ℝ := profile x / x^3

def rate (t x z : ℝ) : ℝ := t * amplitude x / (x^5 * (1-z^2))

theorem rate_nonneg (ht : 0 ≤ t) (hx : 0 < x) (hx' : x ≤ 1/4)
    (hz : 0 ≤ z) (hz' : z ≤ 1/2) : 0 ≤ rate t x z := by
  have ha := amplitude_nonneg hx.le hx'
  have hq : 0 < 1-z^2 := by nlinarith
  unfold rate
  positivity

private theorem solution_step (hx : 0 < x) (hz : 0 ≤ z) (hz' : z ≤ 1/2) :
    (1-z^2)*x^3 * (solution (x*(1-z)) - 2*solution x + solution (x*(1+z))) =
      z^2 * (curvature x + z^2 * increment x (z^2)) := by
  rw [← profile_identity x hz hz']
  have hm : 0 < 1-z := by linarith
  have hp : 0 < 1+z := by linarith
  unfold solution
  field_simp

theorem solution_force (ht : 0 ≤ t) (ht' : t ≤ 1/256) (hx : 0 < x) (hx' : x ≤ 1/4)
    (hz : 0 ≤ z) (hz' : z ≤ 1/2) (he : t = x*z) :
    sin (π*t) * cos (π*t) * rate t x z ≤
      solution (x*(1-z)) - 2*cos (2*(π*t))*solution x + solution (x*(1+z)) := by
  have hq : 0 < 1-z^2 := by nlinarith
  have hs : 0 ≤ sin (π*t) :=
    (mul_nonneg ht (mul_nonneg (by norm_num) (sineLower_pos ht (by linarith)).le)).trans
      (sin_pi_lower ht (by linarith))
  have hs' : sin (π*t) * cos (π*t) ≤ π*t :=
    (mul_le_of_le_one_right hs (cos_le_one _)).trans (sin_le (by positivity))
  refine (mul_le_mul_of_nonneg_right hs' (rate_nonneg ht hx hx' hz hz')).trans ?_
  apply le_of_mul_le_mul_left _ (mul_pos hq (pow_pos hx 3))
  have ha : (1-z^2)*x^3 * (π*t * rate t x z) = z^2 * (π*amplitude x) := by
    unfold rate
    rw [he]
    field_simp
  have hb : (1-z^2)*x^3 * (4*sin (π*t)^2 * solution x) =
      4*sin (π*t)^2 * ((1-z^2)*profile x) := by
    unfold solution
    field_simp
  have hc := mul_le_mul_of_nonneg_right (short_sine_lower ht ht')
    (mul_nonneg hq.le (profile_pos hx.le (by linarith)))
  have hd := mul_le_mul_of_nonneg_left (amplitude_force hx.le hx') (sq_nonneg z)
  have hi := mul_le_mul_of_nonneg_left (increment_lower hx.le hx' (sq_nonneg z)
    (by nlinarith)) (sq_nonneg (z^2))
  have hc₂ : cos (2*(π*t)) = 1 - 2 * sin (π*t)^2 := by
    rw [Real.cos_two_mul']
    linarith [sin_sq_add_cos_sq (π*t)]
  rw [ha, hc₂]
  rw [he] at hc hb ⊢
  linarith only [solution_step hx hz hz', hb, hc, hd, hi]

end Erdos1045.Perimeter.Uniform
