module

public import Diameter.Defs
public import Diameter.SecantScalar
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.GCongr
import Diameter.BuildAfterFiltersInput

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real

theorem sq_norm (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

theorem norm_add_one_lower (z : ℂ) : 1 - ‖z‖ ≤ ‖1 + z‖ := by
  simpa using norm_sub_norm_le (1 : ℂ) (-z)

theorem one_add_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr hz).trans_le (norm_add_one_lower _))

theorem deriv_re {f : ℝ → ℂ} {d : ℂ} {t : ℝ} (h : HasDerivAt f d t) :
    HasDerivAt (fun x => (f x).re) d.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem deriv_im {f : ℝ → ℂ} {d : ℂ} {t : ℝ} (h : HasDerivAt f d t) :
    HasDerivAt (fun x => (f x).im) d.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

/-- Real differentiation without a choice of logarithm branch. -/
theorem deriv_log_norm {f : ℝ → ℂ} {d : ℂ} {t : ℝ} (h : HasDerivAt f d t)
    (h₀ : f t ≠ 0) :
    HasDerivAt (fun x => 2 * log ‖f x‖) (2 * (d / f t).re) t := by
  have hn : HasDerivAt (fun x => ‖f x‖ ^ 2)
      (2 * (f t).re * d.re + 2 * (f t).im * d.im) t := by
    simp_rw [sq_norm]
    simpa using! ((deriv_re h).pow 2).add ((deriv_im h).pow 2)
  have hh := hn.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr h₀))
  have he : (fun x => log (‖f x‖ ^ 2)) = (fun x => 2 * log ‖f x‖) := by
    ext x
    simp [Real.log_pow]
  rw [← he]
  refine hh.congr_deriv ?_
  rw [Complex.div_re, Complex.normSq_eq_norm_sq]
  ring

/-- Cubic remainder for a complex displacement, obtained by comparison along the radius. -/
theorem log_disk_remainder {z : ℂ} (hz : ‖z‖ < 1) :
    2 * log ‖1 + z‖ ≤ 2 * z.re - (z ^ 2).re +
      2 * ‖z‖ ^ 3 / (3 * (1 - ‖z‖)) := by
  let c := 2 * ‖z‖ ^ 3 / (3 * (1 - ‖z‖))
  let f (t : ℝ) := t * (2 * z.re) - t ^ 2 * (z ^ 2).re + t ^ 3 * c -
    2 * log ‖1 + (t : ℂ) * z‖
  let g (t : ℝ) := t ^ 2 * (3 * c - 2 * (z ^ 3 / (1 + (t : ℂ) * z)).re)
  have hb (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      1 - ‖z‖ ≤ ‖1 + (t : ℂ) * z‖ := by
    have hs : ‖(t : ℂ) * z‖ ≤ ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    exact (sub_le_sub le_rfl hs).trans (norm_add_one_lower _)
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt f (g t) t := by
    have hn := norm_pos_iff.mp ((sub_pos.mpr hz).trans_le (hb t ht))
    have hx := hasDerivAt_id' t
    have hu : HasDerivAt (fun s : ℝ => 1 + (s : ℂ) * z) z t := by
      simpa using ((hx.ofReal_comp.mul_const z).const_add 1)
    have he : z / (1 + (t : ℂ) * z) - z + (t : ℂ) * z ^ 2 =
        (↑(t ^ 2) : ℂ) * (z ^ 3 / (1 + (t : ℂ) * z)) := by
      rw [Complex.ofReal_pow]
      apply mul_right_cancel₀ hn
      rw [add_mul, sub_mul, div_mul_cancel₀ _ hn,
          mul_assoc ((t : ℂ) ^ 2), div_mul_cancel₀ _ hn]
      ring
    have hre := congrArg Complex.re he
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    refine ((((hx.mul_const (2 * z.re)).sub ((hx.pow 2).mul_const (z ^ 2).re)).add
      ((hx.pow 3).mul_const c)).sub (deriv_log_norm hu hn)).congr_deriv ?_
    dsimp [g]
    norm_num
    linarith only [hre]
  have hc : ContinuousOn f (Set.Icc 0 1) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one hc
    (fun s hs => hd s (Set.Ioo_subset_Icc_self hs))
  have h₁ : (z ^ 3 / (1 + (t : ℂ) * z)).re ≤ ‖z‖ ^ 3 / (1 - ‖z‖) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div, norm_pow]
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hz)
      (hb t (Set.Ioo_subset_Icc_self ht))
  have hg : 0 ≤ g t := by
    refine mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ?_)
    dsimp [c]
    apply (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
    have hpos := sub_pos.mpr hz
    field_simp
  rw [he, sub_zero, div_one] at hg
  simpa [f, c] using (sub_nonneg.mp hg)

/-- Uniform two-sided quadratic coefficient test on the disk. -/
theorem log_disk {z : ℂ} {L K : ℝ} (hz : ‖z‖ < 1)
    (hL : 2 * ‖z‖ ≤ 3 * (1 - ‖z‖) * (1 - L))
    (hK : 2 * ‖z‖ ≤ 3 * (1 - ‖z‖) * (K - 1)) :
    2 * log ‖1 + z‖ ≤ 2 * z.re - L * z.re ^ 2 + K * z.im ^ 2 := by
  have h : 2 * ‖z‖ ^ 3 / (3 * (1 - ‖z‖)) ≤
      (1 - L) * z.re ^ 2 + (K - 1) * z.im ^ 2 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) (sub_pos.mpr hz))).mpr
    rw [pow_succ, sq_norm]
    linarith only [mul_le_mul_of_nonneg_right hL (sq_nonneg z.re),
      mul_le_mul_of_nonneg_right hK (sq_nonneg z.im)]
  have he : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by simp [sq]
  linarith only [h, he, log_disk_remainder hz]

/-- Pairing opposite displacements removes every odd power of the forced center. -/
theorem paired_log {z : ℂ} (hz : ‖z‖ < 1) :
    log ‖1 + z‖ + log ‖1 - z‖ ≤ -(z ^ 2).re + ‖z‖ ^ 4 / 2 := by
  have h₁ := one_add_ne_zero hz
  have h₂ : 1 - z ≠ 0 := by
    simpa [sub_eq_add_neg] using one_add_ne_zero (z := -z) (by simpa using hz)
  have he : (1 + z) * (1 - z) = 1 - z ^ 2 := by ring
  have hn : 1 - z ^ 2 ≠ 0 := he ▸ mul_ne_zero h₁ h₂
  rw [← Real.log_mul (norm_ne_zero_iff.mpr h₁) (norm_ne_zero_iff.mpr h₂), ← norm_mul, he]
  have h := Real.log_le_sub_one_of_pos (pow_pos (norm_pos_iff.mpr hn) 2)
  rw [Real.log_pow, Nat.cast_ofNat] at h
  have hnorm : ‖1 - z ^ 2‖ ^ 2 = 1 - 2 * (z ^ 2).re + ‖z‖ ^ 4 := by
    rw [show ‖z‖ ^ 4 = ‖z ^ 2‖ ^ 2 by rw [norm_pow]; ring, sq_norm, sq_norm]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    ring
  linarith only [h, hnorm]

end Erdos1045.Frozen
