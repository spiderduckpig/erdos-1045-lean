module

public import Diameter.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import Diameter.BuildAfterTailWord

/-!
# Variation of the absolute potential

The constant Fourier mode of the absolute value accounts for a definite
part of its squared norm. Subtracting it permits a sharper estimate of
the angular linear term.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Tail

open Real Finset

theorem sine_parabola {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    sin (π * x) ≤ 4 * x * (1 - x) := by
  have ht : |1 - 2 * x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hq : π / 4 ∈ Set.Icc (0 : ℝ) π :=
    ⟨by positivity, by linarith only [pi_pos]⟩
  have hs := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, pi_pos.le⟩ hq
    (sub_nonneg.mpr ht) (abs_nonneg _) (by ring)
  simp only [smul_eq_mul, sin_zero, sin_pi_div_four, mul_zero, zero_add] at hs
  have ht' := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow, sq_abs, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at ht'
  have he : cos (2 * (|1 - 2 * x| * (π / 4))) = sin (π * x) := by
    rw [← cos_pi_div_two_sub]
    rcases le_total 0 (1 - 2 * x) with h | h
    · rw [abs_of_nonneg h]
      congr 1
      ring
    · rw [abs_of_nonpos h, ← cos_neg (π / 2 - π * x)]
      congr 1
      ring
  rw [← he, cos_two_mul_eq_one_sub]
  linarith only [ht']

variable {ι : Type*} {h S : ℝ}

/-- The absolute value is a contraction for the squared difference seminorm. -/
theorem abs_difference (a b : ℝ) : (|a| - |b|) ^ 2 ≤ (a - b) ^ 2 := by
  have hx := abs_norm_sub_norm_le a b
  simp only [Real.norm_eq_abs] at hx
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2

/-- Variance price with a normalized counting measure. -/
theorem absolute_variance [Fintype ι] (f g : ι → ℝ) (hh : 0 ≤ h)
    (hcard : h * Fintype.card ι = 1) (hf : ∀ i, |f i| ≤ 1.571)
    (hspec : (∑ i, g i ^ 2) ≤ 0.251 * ∑ i, f i * g i) :
    h * ∑ i, (|g i| - h * ∑ j, |g j|) ^ 2 ≤ 0.198 ^ 2 := by
  let M := h * ∑ i, |g i|
  have hi : (∑ i, f i * g i) ≤ 1.571 * ∑ i, |g i| := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (hf i) (abs_nonneg _)))
  have h₁ : h * ∑ i, g i ^ 2 ≤ (0.251 * 1.571) * M := by
    unfold M
    linarith only [mul_le_mul_of_nonneg_left hi hh, mul_le_mul_of_nonneg_left hspec hh]
  have he : h * ∑ i, (|g i| - M) ^ 2 = h * ∑ i, g i ^ 2 - M ^ 2 := by
    simp only [sub_sq, sq_abs, sum_add_distrib, sum_sub_distrib, sum_const,
      card_univ, nsmul_eq_mul, ← sum_mul, ← Finset.mul_sum]
    have h₂ := congrArg (fun y : ℝ => y * M ^ 2) hcard
    change h * (Fintype.card ι : ℝ) * M ^ 2 = 1 * M ^ 2 at h₂
    unfold M at *
    linarith only [h₂]
  change h * ∑ i, (|g i| - M) ^ 2 ≤ _
  rw [he]
  linarith only [h₁, sq_nonneg (M - 0.251 * 1.571 / 2)]

/-- Double Cauchy-Schwarz with the angular energy and the first forward difference. -/
theorem angular_spectral (t : Finset ι) (K z T H : ι → ℝ) (hh : 0 ≤ h) (hs : 0 ≤ S)
    (hK : ∀ i ∈ t, 0 ≤ K i) (hz : ∀ i ∈ t, 0 ≤ z i)
    (hsine : ∀ i ∈ t, z i ≤ 4 * h ^ 2 * K i)
    (hθ : (∑ i ∈ t, K i * T i ^ 2) ≤ 2 * h * S ^ 2)
    (hvar : (∑ i ∈ t, H i ^ 2) ≤ 0.198 ^ 2)
    (hdiff : (∑ i ∈ t, (z i * H i) ^ 2) ≤ (6.284 * h) ^ 2) :
    (∑ i ∈ t, z i * T i * H i) ≤ 3.16 * S * h ^ 2 := by
  have hcs : (∑ i ∈ t, z i * H i ^ 2) ≤ 1.245 * h := by
    have hc := sum_mul_sq_le_sq_mul_sq t (fun i => z i * H i) H
    have hn := mul_le_mul hdiff hvar (by positivity) (sq_nonneg _)
    simp only [mul_assoc, ← sq] at hc
    apply le_of_sq_le_sq _ (by positivity : 0 ≤ 1.245 * h)
    linarith only [hc.trans hn, sq_nonneg h]
  have hl : (∑ i ∈ t, 4 * h ^ 2 * (z i * H i ^ 2)) ≤ 4 * h ^ 2 * (1.245 * h) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hcs (by positivity)
  have hpt (i : ι) (hi : i ∈ t) :
      (z i * T i * H i) ^ 2 ≤ (K i * T i ^ 2) * (4 * h ^ 2 * (z i * H i ^ 2)) := by
    linarith only [mul_le_mul_of_nonneg_right (hsine i hi)
      (mul_nonneg (hz i hi) (mul_nonneg (sq_nonneg (T i)) (sq_nonneg (H i))))]
  have hpos (i : ι) (hi : i ∈ t) : 0 ≤ 4 * h ^ 2 * (z i * H i ^ 2) :=
    mul_nonneg (by positivity) (mul_nonneg (hz i hi) (sq_nonneg _))
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul t
    (fun i hi => mul_nonneg (hK i hi) (sq_nonneg (T i))) hpos hpt
  have hlast := hc.trans (mul_le_mul hθ hl (sum_nonneg hpos) (by positivity))
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ 3.16 * S * h ^ 2)
  linarith only [hlast, sq_nonneg (S * h ^ 2)]

end Erdos1045.Tail
