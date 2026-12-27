module

public import Diameter.SmallCsc

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Set

private def p (x : ℝ) := x-x^3/6+x^5/120-x^7/5040

private theorem p_pos {x : ℝ} (hx : 0 < x) (h : x < 11/7) : 0 < p x := by
  have hsq : x^2 < 3 := by nlinarith
  have h₁ := mul_lt_mul_of_pos_left hsq hx
  have h₂ := mul_lt_mul_of_pos_left hsq (pow_pos hx 5)
  unfold p
  linarith [pow_pos hx 5]

set_option maxHeartbeats 1500000 in
private theorem p_bound {x : ℝ} (hx : 0 < x) (h : x < 11/7) :
    1 / p x ^ 2 ≤ 1/x^2 + 1/(22/7-x)^2 + 117/500 := by
  have hp := p_pos hx h
  have hq : 0 < 22-7*x := by linarith
  rw [show 1/(22/7-x)^2 = 49/(22-7*x)^2 by
    rw [show 22/7-x = (22-7*x)/7 by ring,div_pow,div_div_eq_mul_div]; norm_num]
  field_simp
  apply sub_nonneg.mp
  let y := x/(11-7*x)
  have hy : 0 < y := div_pos hx (by linarith)
  have he : x = 11*y/(1+7*y) := by
    apply (eq_div_iff (by positivity)).mpr
    have hr : (11-7*x)*y=x := by
      unfold y
      field_simp [show 11-7*x ≠ 0 by linarith]
    linarith
  rw [he]
  unfold p
  field_simp
  ring_nf
  field_simp
  ring_nf
  positivity

private theorem pole_both_half {x : ℝ} (hx : 0 < x) (hx' : x ≤ π/2) :
    1 / sin x ^ 2 ≤ 1/x^2 + 1/(π-x)^2 + 117/500 := by
  have h : x < 11/7 := by linarith [pi_lt_d4]
  have hp := p_pos hx h
  have hs : p x ≤ sin x := Perimeter.sin_seven hx.le
  have hq : 0 < π-x := by linarith [pi_pos]
  have hq' : π-x ≤ 22/7-x := by linarith [pi_lt_d4]
  calc
    _ ≤ 1 / p x ^ 2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le hs 2)
    _ ≤ _ := (p_bound hx h).trans (by gcongr)

/-- Joint control of the two endpoint singularities of the log-sine curvature. -/
theorem pole_both {x : ℝ} (hx : x ∈ Ioo 0 π) :
    pole x - 1 / (π-x)^2 ≤ 117/500 := by
  unfold pole
  rcases le_or_gt x (π/2) with h|h
  · linarith [pole_both_half hx.1 h]
  · have hb := pole_both_half (sub_pos.mpr hx.2) (by linarith)
    rw [sin_pi_sub,sub_sub_cancel] at hb
    linarith

end Erdos1045.Sine
