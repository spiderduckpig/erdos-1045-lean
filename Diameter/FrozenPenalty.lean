module

public import Diameter.Defs
public import Diameter.FrozenSector

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

variable {X Y : ℂ} {x : ℝ}

/-- Multiplication by (1-x²)/(1+X) differs from the identity by at most x. -/
theorem inversion_error (hX : ‖X‖ ≤ x) (hx : x < 1) (Y : ℂ) :
    ‖Complex.ofReal (1 - x ^ 2) * (Y / (1 + X)) - Y‖ ^ 2 ≤ x ^ 2 * ‖Y‖ ^ 2 := by
  have hn := one_add_ne_zero (hX.trans_lt hx)
  have h₀ := (norm_nonneg _).trans hX
  have h₁ : x ^ 2 < 1 := by nlinarith
  have h₂ : ‖(↑(x ^ 2) : ℂ) + X‖ ^ 2 ≤ x ^ 2 * ‖1 + X‖ ^ 2 := by
    have hh := mul_nonneg (sub_nonneg.mpr h₁.le)
      (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg X) hX 2))
    rw [sq_norm X] at hh
    rw [sq_norm, sq_norm]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im]
    linarith only [hh]
  have he : Complex.ofReal (1 - x ^ 2) * (Y / (1 + X)) - Y =
      -((↑(x ^ 2) : ℂ) + X) * (Y / (1 + X)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    apply mul_right_cancel₀ hn
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hn, mul_assoc, div_mul_cancel₀ _ hn]
    ring
  rw [he, norm_mul, norm_neg, mul_pow]
  apply (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)).trans_eq
  rw [mul_assoc, ← mul_pow, ← norm_mul, mul_div_cancel₀ _ hn]

theorem complete_real {L c : ℝ} (h : 0 < c + L) (y e : ℝ) :
    -L * (y + e) ^ 2 ≤ -(L * c / (c + L)) * y ^ 2 + c * e ^ 2 := by
  apply le_of_mul_le_mul_left _ h
  rw [mul_add, ← mul_assoc _ _ (y ^ 2), mul_neg, mul_div_cancel₀ _ h.ne']
  linarith only [sq_nonneg (L * y + (c + L) * e)]

theorem complete_imag {K c : ℝ} (h : 0 < c - K) (y e : ℝ) :
    K * (y + e) ^ 2 ≤ K * c / (c - K) * y ^ 2 + c * e ^ 2 := by
  apply le_of_mul_le_mul_left _ h
  rw [mul_add, ← mul_assoc _ _ (y ^ 2), mul_div_cancel₀ _ h.ne']
  linarith only [sq_nonneg (K * y - (c - K) * e)]

namespace Row

variable {r : Row}

theorem Valid.kap_ge (hr : r.Valid) : r.ell ≤ r.kap := by
  have hc := hr.pen
  have hk := hr.high
  have hl := hr.low
  have hu := hr.unit
  have hc' : 0 < r.lam := by linarith
  have h₁ : r.L * r.lam / (r.lam + r.L) ≤ r.L := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have h₂ : r.K ≤ r.K * r.lam / (r.lam - r.K) := by
    apply (le_div_iff₀ (sub_pos.mpr hc)).mpr
    nlinarith
  exact div_le_div_of_nonneg_right (by linarith [mul_nonneg hc'.le (sq_nonneg r.x)]) (sq_nonneg _)

theorem Valid.penalty (hr : r.Valid) (hx : ‖X‖ ≤ r.x) (Y : ℂ) :
    -r.L * (Y / (1 + X)).re ^ 2 + r.K * (Y / (1 + X)).im ^ 2 ≤
      -r.ell * Y.re ^ 2 + r.kap * Y.im ^ 2 := by
  let e := Complex.ofReal (1 - r.x ^ 2) * (Y / (1 + X)) - Y
  have hh : ‖e‖ ^ 2 ≤ r.x ^ 2 * ‖Y‖ ^ 2 := inversion_error hx hr.x_lt Y
  rw [sq_norm, sq_norm] at hh
  have hk := hr.high
  have hc := hr.pen
  have hc' : 0 < r.lam := by linarith
  have hL := hr.low
  have h₁ := complete_real (show 0 < r.lam + r.L by positivity) Y.re e.re
  have h₂ := complete_imag (sub_pos.mpr hr.pen) Y.im e.im
  have hre : Y.re + e.re = (1 - r.x ^ 2) * (Y / (1 + X)).re := by
    simp only [e, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : Y.im + e.im = (1 - r.x ^ 2) * (Y / (1 + X)).im := by
    simp only [e, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre] at h₁
  rw [him] at h₂
  have h₃ : 0 < (1 - r.x ^ 2) ^ 2 := by
    have h₄ : 0 < 1 - r.x ^ 2 := by nlinarith only [hr.x₀, hr.x₁]
    positivity
  apply le_of_mul_le_mul_left _ h₃
  unfold ell kap
  rw [mul_add _ (-(_ / _) * _), ← mul_assoc _ (-(_ / _)) _, mul_neg,
    mul_div_cancel₀ _ h₃.ne', ← mul_assoc _ (_ / _) _, mul_div_cancel₀ _ h₃.ne']
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hh hc'.le]

/-- Pointwise upper bound with all quadratic terms in the original frame. -/
theorem Valid.chord (hr : r.Valid) (hx : ‖X‖ ≤ r.x) (hy : ‖Y‖ ≤ r.rad)
    (hn : 1 + X + Y ≠ 0) (hw : ‖1 + X + Y‖ ≤ 1.8)
    (ha : |(1 + X + Y).arg| ≤ 0.27) :
    2 * Real.log ‖1 + X + Y‖ ≤ 2 * Real.log ‖1 + X‖ +
      2 * (Y / (1 + X)).re - r.ell * Y.re ^ 2 + r.kap * Y.im ^ 2 := by
  have h := hr.log_ratio hx hy hn hw ha
  have hX := hx.trans_lt hr.x_lt
  rw [quotient_eq hX, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr (one_add_ne_zero hX))] at h
  linarith only [h, hr.penalty hx Y]

end Row

end Erdos1045.Frozen
