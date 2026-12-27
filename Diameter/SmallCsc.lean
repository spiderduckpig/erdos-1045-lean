module

public import Diameter.PerimeterSine
import Diameter.BuildAfterSaturationSinePhase

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Set

/-- Removing the pole at zero leaves an increasing curvature. -/
def pole (x : ℝ) := 1 / sin x ^ 2 - 1 / x ^ 2

theorem cube_sin {x : ℝ} (hx : 0 < x) (hx' : x < π) :
    x^3 * cos x ≤ sin x^3 := by
  have hs := sin_pos_of_pos_of_lt_pi hx hx'
  rcases le_or_gt x (π/2) with h | h
  · have hh := mul_le_mul_of_nonneg_left (Perimeter.cot_first ⟨hx.le,h⟩) (sq_nonneg x)
    have hsq : x^2 - x^4/3 ≤ sin x^2 := by
      have hl := mul_le_mul_of_nonneg_left (sin_ge_sub_cube hx.le) hx.le
      linarith [sq_nonneg (x-sin x)]
    linarith [mul_le_mul_of_nonneg_right hsq hs.le]
  · have hc : cos x ≤ 0 := by
      rw [← cos_pi_div_two]
      exact cos_le_cos_of_nonneg_of_le_pi (by positivity) hx'.le h.le
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc).trans (by positivity)

theorem pole_mono : MonotoneOn pole (Ioo 0 π) := by
  intro a ha b hb hab
  have hd (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt pole (2 * (sin x ^ 3 - x ^ 3 * cos x) / (x ^ 3 * sin x ^ 3)) x := by
    have hxp := ha.1.trans_le hx.1
    have hs := sin_pos_of_pos_of_lt_pi hxp (hx.2.trans_lt hb.2)
    have h₁ := (hasDerivAt_const x (1:ℝ)).fun_div ((hasDerivAt_sin x).pow 2)
      (by simpa using hs.ne')
    have h₂ := (hasDerivAt_const x (1:ℝ)).fun_div ((hasDerivAt_id' x).pow 2)
      (by simpa using hxp.ne')
    refine (h₁.sub h₂).congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    ring
  obtain ⟨x,hx,he⟩ := Perimeter.mean_value hab hd
  have hxp := ha.1.trans_le hx.1
  have hs := sin_pos_of_pos_of_lt_pi hxp (hx.2.trans_lt hb.2)
  have h₁ := sub_nonneg.mpr (cube_sin hxp (hx.2.trans_lt hb.2))
  have h₂ := sub_nonneg.mpr hab
  apply sub_nonneg.mp
  rw [he]
  positivity

private theorem first_ratio {x : ℝ} (hx : 0 < x) (hx' : x ≤ π/2) :
    1+x^2/6 ≤ x / sin x := by
  let f (t : ℝ) := t / sin t - (1+t^2/6)
  suffices 0 ≤ f x from sub_nonneg.mp this
  by_contra! h
  let a := min x (√(-f x))
  have ha : 0 < a := lt_min hx (sqrt_pos.mpr (neg_pos.mpr h))
  have hax : a ≤ x := min_le_left _ _
  have hd (t : ℝ) (ht : t ∈ Icc a x) :
      HasDerivAt f ((sin t - t*cos t)/sin t^2 - t/3) t := by
    have hs := sin_pos_of_pos_of_lt_pi (ha.trans_le ht.1) (by linarith [ht.2,pi_pos])
    have hi := hasDerivAt_id' t
    refine ((hi.fun_div (hasDerivAt_sin t) hs.ne').sub
      (((hi.pow 2).div_const 6).const_add 1)).congr_deriv ?_
    ring
  obtain ⟨t,ht,he⟩ := Perimeter.mean_value hax hd
  have ht₀ := ha.trans_le ht.1
  have hs := sin_pos_of_pos_of_lt_pi ht₀ (by linarith [ht.2,pi_pos])
  have h₁ : t/3 ≤ (sin t - t*cos t)/sin t^2 := by
    apply (le_div_iff₀ (by positivity : 0 < sin t ^ 2)).mpr
    have hc := Perimeter.cot_first (show t ∈ Icc 0 (π/2) from ⟨ht₀.le,ht.2.trans hx'⟩)
    linarith [mul_le_mul_of_nonneg_left (sin_le ht₀.le) (mul_nonneg ht₀.le hs.le)]
  have hf : 0 ≤ f x - f a := he.symm ▸
    mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hax)
  have has := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have hl : 1 ≤ a/sin a := (one_le_div has).mpr (sin_le ha.le)
  have hsa : a^2 ≤ -f x := by
    have hsq := (sq_le_sq₀ ha.le (sqrt_nonneg (-f x))).mpr
      (show a ≤ √(-f x) from min_le_right _ _)
    rwa [sq_sqrt (neg_nonneg.mpr h.le)] at hsq
  have hfa : f a = a / sin a - (1+a^2/6) := rfl
  linarith

theorem pole_lower {x : ℝ} (hx : x ∈ Ioo 0 π) : 1/3 ≤ pole x := by
  let a := min x (π/2)
  have ha : 0 < a := lt_min hx.1 (by positivity)
  have hax : a ≤ x := min_le_left _ _
  have hapi := hax.trans_lt hx.2
  apply le_trans _ (pole_mono ⟨ha,hapi⟩ hx hax)
  have hs := sin_pos_of_pos_of_lt_pi ha hapi
  have hl := first_ratio ha (min_le_right _ _)
  have hv := pow_le_pow_left₀ (by positivity) hl 2
  have he : a^2 * pole a = (a / sin a)^2 - 1 := by
    unfold pole
    field_simp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  rw [he]
  linarith [sq_nonneg (a^2)]

end Erdos1045.Sine
