module

public import Diameter.FrozenLog
public import Diameter.FrozenStep
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

variable {X Y z u w : ℂ}

/-- A small displacement of the reference direction stays inside a narrow sector. -/
theorem forced_sector (hX : ‖X‖ ≤ 0.065) :
    0.9978 * ‖1 + X‖ ≤ (1 + X).re ∧ |(1 + X).im| ≤ 0.067 * ‖1 + X‖ := by
  have h₁ : ‖X‖ ^ 2 = ‖1 + X‖ ^ 2 - 2 * (1 + X).re + 1 := by
    rw [sq_norm, sq_norm]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
    ring
  have h₂ : 0.9978 * ‖1 + X‖ ≤ (1 + X).re := by
    linarith only [h₁, pow_le_pow_left₀ (norm_nonneg _) hX 2, sq_nonneg (‖1 + X‖ - 0.9978)]
  refine ⟨h₂, ?_⟩
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  linarith only [sq_norm (1 + X), pow_le_pow_left₀ (by positivity) h₂ 2,
    sq_nonneg ‖1 + X‖]

/-- The argument bound on the full chord, after dividing by the forced displacement. -/
theorem quotient_sector (hw : |w.arg| ≤ 0.27) (hu : ‖X‖ ≤ 0.065) :
    (1 - 0.057) * ‖w / (1 + X)‖ ≤ (w / (1 + X)).re := by
  have hn : 0 < ‖1 + X‖ := norm_pos_iff.mpr
    (one_add_ne_zero (hu.trans_lt (by norm_num)))
  obtain ⟨h₁,h₂⟩ := forced_sector hu
  have h₃ : 0.96355 * ‖w‖ ≤ w.re := by
    rw [← Complex.norm_mul_cos_arg, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hs := pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [sq_abs] at hs
    linarith only [hs, Real.one_sub_sq_div_two_le_cos (x := w.arg)]
  have h₄ : |w.im| ≤ 0.27 * ‖w‖ := by
    rw [← Complex.norm_mul_sin_arg, abs_mul, abs_of_nonneg (norm_nonneg w), mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.abs_sin_le_abs.trans hw) (norm_nonneg w)
  have h₅ : -(0.27 * ‖w‖ * (0.067 * ‖1 + X‖)) ≤ w.im * (1 + X).im := by
    apply (abs_le.mp _).1
    rw [abs_mul]
    exact mul_le_mul h₄ h₂ (abs_nonneg _) (by positivity)
  have h₆ := mul_le_mul h₃ h₁ (by positivity) ((show 0 ≤ 0.96355 * ‖w‖ by positivity).trans h₃)
  rw [norm_div, Complex.div_re, Complex.normSq_eq_norm_sq]
  field_simp
  linarith only [h₅, h₆, mul_nonneg (norm_nonneg w) hn.le]

theorem quotient_eq (hX : ‖X‖ < 1) (Y : ℂ) :
    1 + Y / (1 + X) = (1 + X + Y) / (1 + X) := by
  rw [add_div, div_self (one_add_ne_zero hX)]

namespace Row

variable {r : Row}

theorem Valid.x_lt (hr : r.Valid) : r.x < 1 := hr.x₁.trans_lt (by norm_num)

theorem Valid.y_div_le (hr : r.Valid) (hx : ‖X‖ ≤ r.x) {m : ℝ} (hy : ‖Y‖ ≤ m) :
    ‖Y / (1 + X)‖ ≤ m / (1 - r.x) := by
  have h₁ : 1 - r.x ≤ ‖1 + X‖ := (sub_le_sub le_rfl hx).trans (norm_add_one_lower X)
  rw [norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans hy) hy (sub_pos.mpr hr.x_lt) h₁

/-- Both sufficient scalar tests use data from the original chord and its decomposition. -/
theorem Valid.log_ratio (hr : r.Valid) (hx : ‖X‖ ≤ r.x) (hy : ‖Y‖ ≤ r.rad)
    (hn : 1 + X + Y ≠ 0) (hw : ‖1 + X + Y‖ ≤ 1.8)
    (ha : |(1 + X + Y).arg| ≤ 0.27) :
    2 * Real.log ‖1 + Y / (1 + X)‖ ≤
      2 * (Y / (1 + X)).re - r.L * (Y / (1 + X)).re ^ 2 + r.K * (Y / (1 + X)).im ^ 2 := by
  have hX := hx.trans_lt hr.x_lt
  have hpos := sub_pos.mpr hr.x_lt
  rcases hr.scalar with hs | hd
  · have hq : Secant.Sector (1 + Y / (1 + X)) 0.057 r.L r.K := by
      rw [quotient_eq hX]
      refine ⟨quotient_sector ha (hx.trans hr.x₁), hr.low.le, hr.unit, ?_, ?_, hs.2.le⟩
      · have h₁ := hr.y_div_le hx hw
        apply le_trans _ hs.1
        apply mul_le_mul_of_nonneg_left _ hr.low.le
        have he : 3.6 / (1 - r.x) = 2 * (1.8 / (1 - r.x)) := by ring
        rw [he]
        gcongr
      · linarith only [hr.high, hr.low]
    exact Secant.log_secant hq (by rw [quotient_eq hX]; exact div_ne_zero hn (one_add_ne_zero hX))
  · have h₁ := (le_div_iff₀ hpos).mp (hr.y_div_le hx hy)
    have hz : ‖Y / (1 + X)‖ < 1 :=
      (hr.y_div_le hx hy).trans_lt ((div_lt_one hpos).mpr hd.1)
    have hand {c : ℝ} (hc : 0 ≤ c) (hh : 2 * r.rad ≤ 3 * (1 - r.x - r.rad) * c) :
        2 * ‖Y / (1 + X)‖ ≤ 3 * (1 - ‖Y / (1 + X)‖) * c := by
      apply le_of_mul_le_mul_right _ hpos
      linarith only [h₁, hh, mul_le_mul_of_nonneg_right h₁ hc]
    exact log_disk hz (hand (sub_nonneg.mpr hr.unit.le) hd.2.1)
      (hand (sub_nonneg.mpr hr.high.le) hd.2.2)

end Row

end Erdos1045.Frozen
