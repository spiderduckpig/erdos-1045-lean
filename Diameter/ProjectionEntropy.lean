module

public import Diameter.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import Diameter.BuildAfterSaturationArc

/-!
# Chord entropy and squared deviations

The quantity `k * phi r - (r - 1)^2` has derivative of sign
`(r - 1) * (k - 2*r)`. This gives a sharp endpoint test for all ratios up to R.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection

open Finset

abbrev phi (r : ℝ) : ℝ := r - 1 - Real.log r

theorem phi_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ phi r :=
  sub_nonneg.mpr (Real.log_le_sub_one_of_pos hr)

theorem phi_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : phi x ≤ phi y := by
  have hx' : 0 < x := by linarith
  have hy : 0 < y := hx'.trans_le hxy
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx')
  rw [Real.log_div hy.ne' hx'.ne'] at h
  have hdiv : y / x ≤ y - x + 1 := by
    rw [div_le_iff₀ hx']
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hxy)]
  unfold phi
  linarith

theorem le_one_add_phi_add_sqrt {r : ℝ} (hr : 0 < r) :
    r ≤ 1 + phi r + Real.sqrt (2 * phi r) := by
  rcases le_total r 1 with h | h
  · linarith [phi_nonneg hr, Real.sqrt_nonneg (2 * phi r)]
  have he := Real.quadratic_le_exp_of_nonneg (Real.log_nonneg h)
  rw [Real.exp_log hr] at he
  have hl : Real.log r ≤ Real.sqrt (2 * phi r) := by
    apply Real.le_sqrt_of_sq_le
    unfold phi
    linarith
  unfold phi at *
  linarith

private theorem phi_gap_mvt (k : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ∃ t ∈ Set.Ioo x y,
      (k * phi y - (y - 1)^2) - (k * phi x - (x - 1)^2) =
        (t - 1) * (k - 2 * t) / t * (y - x) := by
  let f (u : ℝ) := k * phi u - (u - 1)^2
  let d (u : ℝ) := (u - 1) * (k - 2 * u) / u
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt f (d u) u := by
    have h₁ := (hasDerivAt_id' u).sub_const 1
    have h₂ := (h₁.sub (Real.hasDerivAt_log hu.ne')).const_mul k
    change HasDerivAt (fun t => k * (t - 1 - Real.log t) - (t - 1)^2) (d u) u
    convert (h₂.sub (h₁.pow 2)) using 1
    dsimp [d]
    field_simp
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f d hxy
    (fun u hu => (hd u (hx.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun u hu => hd u (hx.trans hu.1))
  exact ⟨t, ht, ((eq_div_iff (sub_pos.mpr hxy).ne').mp he).symm⟩

theorem sq_le_mul_phi_of_le_half {k r : ℝ} (hr : 0 < r)
    (hk : 2 ≤ k) (hrk : 2 * r ≤ k) : (r - 1)^2 ≤ k * phi r := by
  rcases lt_trichotomy r 1 with h | h | h
  · obtain ⟨t, ht, he⟩ := phi_gap_mvt k hr h
    have h₁ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2.le)
      (show 0 ≤ k - 2 * t by linarith [ht.2])
    have h₂ := mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg h₁ (hr.trans ht.1).le) (sub_pos.mpr h).le
    rw [show phi 1 = 0 by simp [phi]] at he
    linarith
  · simp [h, phi]
  · obtain ⟨t, ht, he⟩ := phi_gap_mvt k one_pos h
    have h₁ := mul_nonneg (sub_pos.mpr ht.1).le (show 0 ≤ k - 2 * t by linarith [ht.2])
    have h₂ := mul_nonneg (div_nonneg h₁ (one_pos.trans ht.1).le) (sub_pos.mpr h).le
    rw [show phi 1 = 0 by simp [phi]] at he
    linarith

/-- A single upper endpoint check suffices to compare squared error to entropy. -/
theorem sq_le_mul_phi {k r R : ℝ} (hr : 0 < r)
    (hk : 2 ≤ k) (hrR : r ≤ R) (hR : (R - 1)^2 ≤ k * phi R) :
    (r - 1)^2 ≤ k * phi r := by
  rcases le_or_gt (2 * r) k with h | h
  · exact sq_le_mul_phi_of_le_half hr hk h
  rcases hrR.eq_or_lt with he | he
  · exact he.symm ▸ hR
  obtain ⟨t, ht, ht'⟩ := phi_gap_mvt k hr he
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t - 1 by linarith [ht.1])
    (show k - 2 * t ≤ 0 by linarith [ht.1])
  have h₂ := mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg h₁ (hr.trans ht.1).le) (sub_pos.mpr he).le
  linarith

theorem sq_div_max_le_two_phi {r : ℝ} (hr : 0 < r) :
    (r - 1)^2 / max 1 r ≤ 2 * phi r := by
  have h : 0 < max 1 r := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [div_le_iff₀ h, mul_right_comm]
  exact sq_le_mul_phi_of_le_half hr
    (by linarith [le_max_left (1 : ℝ) r]) (by linarith [le_max_right (1 : ℝ) r])

theorem phi_four : 1.61 < phi 4 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  unfold phi
  linarith [Real.log_two_lt_d9]

theorem phi_seven : 4 < phi 7 := by
  have h₈ : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 8 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h
  unfold phi
  linarith [Real.log_two_lt_d9]

theorem phi_thirty_two : 27.5 < phi 32 := by
  have h : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2^5 by norm_num, Real.log_pow]
    norm_num
  unfold phi
  linarith [Real.log_two_lt_d9]

variable {ι : Type*} [Fintype ι]

theorem radius_lt_of_entropy {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {R : ℝ} (hR : 1 ≤ R) (h : ∑ i, phi (r i) < phi R) (i : ι) : r i < R := by
  refine lt_of_not_ge fun hi => ?_
  have h₁ : phi (r i) ≤ ∑ j, phi (r j) :=
    single_le_sum (f := fun j => phi (r j)) (fun j _ => phi_nonneg (hr j)) (mem_univ i)
  exact (h.not_ge ((phi_mono hR hi).trans h₁))

theorem deviations_of_entropy {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {k R : ℝ} (hk : 2 ≤ k) (hR : 1 ≤ R) (h : ∑ i, phi (r i) < phi R)
    (hend : (R - 1)^2 ≤ k * phi R) :
    ∑ i, (r i - 1)^2 ≤ k * ∑ i, phi (r i) := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => sq_le_mul_phi (hr i) hk
    (radius_lt_of_entropy hr hR h i).le hend

end Erdos1045.Projection
