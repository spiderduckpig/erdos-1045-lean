module

public import Diameter.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
import Diameter.BuildAfterSecantFamily14

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open scoped ComplexConjugate

private theorem horizontal_error {s u x R : ℝ}
    (hx : 0 < x) (hR : x ≤ R) (hx1 : x ≤ 1)
    (hs : x / 4 ≤ s) (hu : s ^ 2 + u ^ 2 = 1) :
    s ^ 2 - R ^ 2 / 16 ≤ 5 / 4 * (s - x / 4) := by
  have hs1 : s ≤ 1 := le_of_sq_le_sq (by nlinarith [sq_nonneg u]) (by norm_num)
  have hr : x ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hx.le (hx.le.trans hR)).mpr hR
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 5 / 4 - (s + x / 4) by linarith)]

private theorem vertical_product {u v : ℝ} (huv : 0 ≤ u * v) :
    u ^ 2 ≤ u * v ∨ v ^ 2 ≤ u * v := by
  rcases le_total (u ^ 2) (v ^ 2) with h | h
  · left
    apply le_of_sq_le_sq _ huv
    rw [mul_pow, sq (u ^ 2)]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg u)
  · right
    apply le_of_sq_le_sq _ huv
    rw [mul_pow, sq (v ^ 2)]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg v)

/-- Price of a missing opposite chord, in coordinates along a diameter.
The two inward unit directions have components (s,u) and (-t,v). -/
theorem contact_cost_coordinates {s t u v x y R : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxR : x ≤ R) (hyR : y ≤ R) (hR : R ≤ 1)
    (hs : x / 4 ≤ s) (ht : y / 4 ≤ t)
    (hu : s ^ 2 + u ^ 2 = 1) (hv : t ^ 2 + v ^ 2 = 1) (huv : 0 ≤ u * v) :
    2 * x * y * (1 - R ^ 2 / 8) ≤
      4 - ((x * s + y * t - 2) ^ 2 + (x * u - y * v) ^ 2) := by
  have hx1 := hxR.trans hR
  have hy1 := hyR.trans hR
  have hse := horizontal_error hx hxR hx1 hs hu
  have hte := horizontal_error hy hyR hy1 ht hv
  have h : 1 - R ^ 2 / 8 ≤ u * v - s * t + 2 * (s - x / 4) + 2 * (t - y / 4) := by
    rcases vertical_product huv with hp | hp <;>
      nlinarith only [hu, hv, hp, hs, ht, hse, hte, sq_nonneg (s - t)]
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * x * y by positivity)
  have h₂ := mul_nonneg (mul_nonneg hx.le (sub_nonneg.mpr hy1)) (sub_nonneg.mpr hs)
  have h₃ := mul_nonneg (mul_nonneg hy.le (sub_nonneg.mpr hx1)) (sub_nonneg.mpr ht)
  linear_combination h₁ + 4 * h₂ + 4 * h₃ + x^2 * hu + y^2 * hv

private theorem normalized_components {p : ℂ} {x : ℝ}
    (hx : 0 < x) (hp : ‖p‖ = 2 * x) (hd : ‖p - 4‖ ≤ 4) :
    ∃ s u : ℝ, p.re = 2 * x * s ∧ p.im = 2 * x * u ∧
      x / 4 ≤ s ∧ s ^ 2 + u ^ 2 = 1 := by
  have h2x : 0 < 2 * x := by positivity
  let s := p.re / (2 * x)
  let u := p.im / (2 * x)
  have hs : p.re = 2 * x * s := (mul_div_cancel₀ _ h2x.ne').symm
  have hu : p.im = 2 * x * u := (mul_div_cancel₀ _ h2x.ne').symm
  have h := Complex.sq_norm_sub_sq_re p
  rw [hp] at h
  refine ⟨s, u, hs, hu, ?_, ?_⟩
  · have hd' := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)).mpr hd
    have hd'' := Complex.sq_norm_sub_sq_re (p - 4)
    norm_num at hd''
    apply le_of_mul_le_mul_left _ h2x
    rw [← hs]
    nlinarith only [hd', hd'', h]
  · rw [hs, hu] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 h2x.ne')
    nlinarith only [h]

/-- Four points on or to one side of a diameter. If the two adjacent
lengths are at most R ≤ 1, their product forces a deficit on the inner chord. -/
theorem contact_cost {A B C D : ℂ} {R : ℝ}
    (hCD : ‖D - C‖ = 2) (hAC : 0 < ‖A - C‖) (hBD : 0 < ‖B - D‖)
    (hAD : ‖A - D‖ ≤ 2) (hBC : ‖B - C‖ ≤ 2)
    (hside : 0 ≤ (conj (D - C) * (A - C)).im * (conj (D - C) * (B - C)).im)
    (hxR : ‖A - C‖ ≤ R) (hyR : ‖B - D‖ ≤ R) (hR : R ≤ 1) :
    2 * ‖A - C‖ * ‖B - D‖ * (1 - R ^ 2 / 8) ≤ 4 - ‖A - B‖ ^ 2 := by
  let w := conj (D - C)
  let p := w * (A - C)
  let q := w * (D - B)
  have hw : ‖w‖ = 2 := by unfold w; rw [Complex.norm_conj, hCD]
  have hw' : w * (D - C) = 4 := by
    unfold w
    rw [Complex.conj_mul', hCD]
    norm_num
  have hp : ‖p‖ = 2 * ‖A - C‖ := by unfold p; rw [norm_mul, hw]
  have hq : ‖q‖ = 2 * ‖B - D‖ := by unfold q; rw [norm_mul, hw, norm_sub_rev D B]
  have hp' : ‖p - 4‖ ≤ 4 := by
    rw [show p - 4 = w * (A - D) by unfold p; rw [← hw']; ring, norm_mul, hw]
    linarith
  have hq' : ‖q - 4‖ ≤ 4 := by
    rw [show q - 4 = w * (C - B) by unfold q; rw [← hw']; ring, norm_mul, hw, norm_sub_rev C B]
    linarith
  obtain ⟨s, u, hps, hpu, hs, hu⟩ := normalized_components hAC hp hp'
  obtain ⟨t, v, hqt, hqv, ht, hv⟩ := normalized_components hBD hq hq'
  have huv : 0 ≤ u * (-v) := by
    change 0 ≤ p.im * (w * (B - C)).im at hside
    rw [show w * (B - C) = 4 - q by unfold q; rw [← hw']; ring,
        Complex.sub_im, hpu, hqv] at hside
    norm_num at hside
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4 * ‖A - C‖ * ‖B - D‖ by positivity)
    nlinarith only [hside]
  have h := contact_cost_coordinates hAC hBD hxR hyR hR hs ht hu
    (show t ^ 2 + (-v) ^ 2 = 1 by rw [neg_sq, hv]) huv
  have hnorm := Complex.sq_norm_sub_sq_re (p + q - 4)
  have hdist : ‖p + q - 4‖ = 2 * ‖A - B‖ := by
    rw [show p + q - 4 = w * (A - B) by unfold p q; rw [← hw']; ring, norm_mul, hw]
  rw [hdist, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      hps, hpu, hqt, hqv] at hnorm
  norm_num at hnorm
  nlinarith only [h, hnorm]

end Erdos1045.Cone
