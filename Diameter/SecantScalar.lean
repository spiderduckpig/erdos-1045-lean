module

public import Diameter.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import Diameter.BuildAfterSmallClosure

/-!
# A quadratic upper bound for the log of a chord ratio

The real estimate is valid on the entire positive axis. The angular
estimate uses the defect `s = ‖z‖ - z.re`, so that its certificate is a
polynomial inequality even when an angular bound is given by a cosine.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant

open Real

/-- The rational lower bound on radial entropy, with the denominator cleared. -/
theorem entropy_lower {r : ℝ} (hr : 0 < r) :
    3 * (r - 1) ^ 2 ≤ 2 * (1 + 2 * r) * (r - 1 - log r) := by
  let f (x : ℝ) := 2 * (x - 1 - log x) - 3 * (x - 1) ^ 2 / (1 + 2 * x)
  let f' (x : ℝ) := 2 * (x - 1) ^ 3 / (x * (1 + 2 * x) ^ 2)
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x := by
    intro x hx
    have hp : 0 < 1 + 2 * x := by positivity
    have ha := (hasDerivAt_id' x).sub_const 1
    have hb := ((hasDerivAt_id' x).const_mul 2).const_add 1
    refine (((ha.sub (Real.hasDerivAt_log hx.ne')).const_mul 2).sub
      (((ha.pow 2).const_mul 3).div hb hp.ne')).congr_deriv ?_
    dsimp [f']
    field_simp
    ring
  have hcont : ∀ {a b : ℝ}, 0 < a → ContinuousOn f (Set.Icc a b) :=
    fun ha _ hx ↦ (hd _ (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  have hmin : f 1 ≤ f r := by
    rcases lt_trichotomy r 1 with h | rfl | h
    · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f f' h (hcont hr)
        (fun x hx ↦ hd x (hr.trans hx.1))
      have hc0 := hr.trans hc.1
      have hneg : f' c ≤ 0 := by
        have h3 : (c - 1) ^ 3 ≤ 0 := by
          rw [pow_succ]
          exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hc.2.le)
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h3) (by positivity)
      rw [he, div_le_iff₀ (sub_pos.mpr h), zero_mul] at hneg
      exact sub_nonpos.mp hneg
    · exact le_rfl
    · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f f' h (hcont zero_lt_one)
        (fun x hx ↦ hd x (zero_lt_one.trans hx.1))
      have hc0 := zero_lt_one.trans hc.1
      have hc1 := sub_pos.mpr hc.1
      have hpos : 0 ≤ f' c := by dsimp [f']; positivity
      rw [he, le_div_iff₀ (sub_pos.mpr h), zero_mul] at hpos
      exact sub_nonneg.mp hpos
  have h1 : f 1 = 0 := by simp [f]
  rw [h1] at hmin
  have h := (div_le_iff₀ (by positivity : 0 < 1 + 2 * r)).mp (sub_nonneg.mp hmin)
  exact h.trans_eq (by ring)

/-- A lower bound with an adjustable coefficient and a radius cutoff. -/
theorem entropy_mul {r A L : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (hL : L * (1 + 2 * r) ≤ 3 * A) :
    L * (r - 1) ^ 2 ≤ 2 * A * (r - 1 - log r) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + 2 * r)
  calc
    _ = (L * (1 + 2 * r)) * (r - 1) ^ 2 := by ring
    _ ≤ 3 * A * (r - 1) ^ 2 := mul_le_mul_of_nonneg_right hL (sq_nonneg _)
    _ = A * (3 * (r - 1) ^ 2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (entropy_lower hr) hA).trans_eq (by ring)

private theorem defect_coeff {r s h d C B : ℝ}
    (hr : 0 ≤ r) (hsh : s ≤ h * r) (hd : 0 < d) (hC : 0 ≤ C)
    (hdisc : h * B ^ 2 ≤ d * (C * (2 - h) - 2 * B)) :
    s * B ^ 2 ≤ d * (C * (2 * r - s) - 2 * B * r) := by
  calc
    _ ≤ h * r * B ^ 2 := mul_le_mul_of_nonneg_right hsh (sq_nonneg _)
    _ = r * (h * B ^ 2) := by ring
    _ ≤ r * (d * (C * (2 - h) - 2 * B)) := mul_le_mul_of_nonneg_left hdisc hr
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hsh (mul_nonneg hd.le hC)]

/-- A sector estimate with adjustable radial and angular coefficients.
Writing `s = r (1 - cos β)` makes this a polynomial in the two real inputs
apart from the one real logarithm. -/
theorem entropy_sector {r s h A L C B : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) (hsh : s ≤ h * r)
    (hA : 0 ≤ A) (hL : L < A) (hR : L * (1 + 2 * r) ≤ 3 * A)
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hdisc : h * B ^ 2 ≤ (A - L) * (C * (2 - h) - 2 * B)) :
    0 ≤ 2 * A * (r - 1 - log r) - L * (r - 1) ^ 2 +
      s * (C * (2 * r - s) - 2 * B) := by
  have hd := sub_pos.mpr hL
  have hq := defect_coeff hr.le hsh hd hC hdisc
  rcases le_total r 1 with hr1 | hr1
  · have hrad := entropy_mul (L := A) hr hA (by linarith only [mul_le_mul_of_nonneg_left hr1 hA])
    have hsq : 0 ≤ (A - L) * (r - 1) ^ 2 + s * (C * (2 * r - s) - 2 * B) := by
      apply nonneg_of_mul_nonneg_left _ hd
      linarith only [sq_nonneg ((A - L) * (r - 1) + s * B), mul_le_mul_of_nonneg_left hq hs]
    linarith only [hrad, hsq]
  · have hq' := nonneg_of_mul_nonneg_right ((mul_nonneg hs (sq_nonneg _)).trans hq) hd
    have ht : 0 ≤ C * (2 * r - s) - 2 * B := by
      linarith only [hq', mul_le_mul_of_nonneg_left hr1 hB]
    exact add_nonneg (sub_nonneg.mpr (entropy_mul hr hA hR)) (mul_nonneg hs ht)

/-- Quadratic support allowing an entropy charge and an angular charge. -/
theorem charged {z : ℂ} {h A L K W : ℝ} (hz : z ≠ 0)
    (hsector : (1 - h) * ‖z‖ ≤ z.re)
    (hA : 0 ≤ A) (hL : L < A) (hR : L * (1 + 2 * ‖z‖) ≤ 3 * A)
    (hK : 0 ≤ K + L) (hW : 0 ≤ 1 + L - W)
    (hdisc : h * (1 + L - W) ^ 2 ≤
      (A - L) * ((K + L) * (2 - h) - 2 * (1 + L - W))) :
    2 * (‖z‖ - z.re) - 2 * A * (‖z‖ - 1 - log ‖z‖) ≤
      K * z.im ^ 2 - L * (z.re - 1) ^ 2 + 2 * W * (‖z‖ - z.re) := by
  have hs : ‖z‖ - z.re ≤ h * ‖z‖ := by linarith only [hsector]
  have hc := entropy_sector (norm_pos_iff.mpr hz) (sub_nonneg.mpr (Complex.re_le_norm z))
    hs hA hL hR hK hW hdisc
  rw [← Complex.sq_norm_sub_sq_re]
  linarith only [hc]

/-- Conditions to check at a ratio of two chords. The logarithm is used only
when the ratio is nonzero. -/
structure Sector (z : ℂ) (h L K : ℝ) : Prop where
  angle : (1 - h) * ‖z‖ ≤ z.re
  lower : 0 ≤ L
  upper : L < 1
  radius : L * (1 + 2 * ‖z‖) ≤ 3
  coeff : 0 ≤ K + L
  disc : h * (1 + L) ^ 2 ≤ (1 - L) * ((K + L) * (2 - h) - 2 * (1 + L))

/-- Admissible coefficients from an upper bound on the radius. -/
theorem Sector.of_bounds {z : ℂ} {R h L K : ℝ} (hr : ‖z‖ ≤ R)
    (hang : (1 - h) * ‖z‖ ≤ z.re) (hh : 0 ≤ h) (hh' : h < 2)
    (hl : 0 ≤ L) (hu : L < 1) (hR : L * (1 + 2 * R) ≤ 3)
    (hK : 1 + 2 * h * (1 + L) / ((2 - h) * (1 - L)) ≤ K) :
    Sector z h L K := by
  have hp := mul_pos (sub_pos.mpr hh') (sub_pos.mpr hu)
  have h1 := (div_le_iff₀ hp).mp (le_sub_iff_add_le'.mpr hK)
  have h2 : 0 ≤ 2 * h * (1 + L) / ((2 - h) * (1 - L)) :=
    div_nonneg (by positivity) hp.le
  refine ⟨hang, hl, hu, ?_, ?_, ?_⟩
  · linarith only [hR, mul_le_mul_of_nonneg_left hr hl]
  · linarith only [hK, hl, h2]
  · linarith only [h1]

/-- The scalar quadratic log secant for a chord divided by its reference. -/
theorem Sector.log_le {z : ℂ} {h L K : ℝ} (H : Sector z h L K) (hz : z ≠ 0) :
    2 * log ‖z‖ ≤ 2 * (z.re - 1) + (K * z.im ^ 2 - L * (z.re - 1) ^ 2) := by
  have hc := charged (A := 1) (W := 0) hz H.angle zero_le_one H.upper
    (by simpa only [mul_one] using H.radius) H.coeff
    (by linarith only [H.lower]) (by simpa only [sub_zero] using H.disc)
  linarith only [hc]

/-- The scalar inequality in displacement coordinates. -/
theorem log_secant {y : ℂ} {h L K : ℝ} (H : Sector (1 + y) h L K) (hy : 1 + y ≠ 0) :
    2 * log ‖1 + y‖ ≤ 2 * y.re - L * y.re ^ 2 + K * y.im ^ 2 := by
  have he := H.log_le hy
  rw [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
    add_sub_cancel_left] at he
  linarith only [he]

end Erdos1045.Secant
