module

public import Diameter.FourierTriangle

/-!
# Angular estimates from the sine and radial parts

Splitting the displacement into two tangent fields gives a direct size
bound in terms of the angular energy and the second moment. The sine part
has zero mean in the chosen orientation.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral

open Finset Real

variable {n : ℕ} [NeZero n] {θ : ZMod n → ℝ} {τ S D : ℝ}

theorem turn_estimates (hτ : 0 ≤ τ) (hτ' : τ ≤ π/2) (hθ : ∀ i, |θ i| ≤ τ)
    (hmean : ∑ i, sin (θ i) = 0) (hS : energy (fun i ↦ (θ i : ℂ)) = S^2)
    (hD : D = (n:ℝ)/2 * ∑ i, (θ i)^2) :
    cos τ ^ 2 * S^2 - D/2 ≤ realEnergy (tangent (turn θ)) ∧
    imagEnergy (tangent (turn θ)) ≤ D/2 ∧ energy (tangent (turn θ)) ≤ S^2 := by
  have hmean' : ∑ i, turn θ i = 0 := hmean
  have hx : cos τ ^ 2 * S^2 ≤ energy (fun i ↦ (turn θ i : ℂ)) := by
    have hc := cos_nonneg_of_mem_Icc (show τ ∈ Set.Icc (-(π/2)) (π/2) from
      ⟨by linarith [pi_pos], hτ'⟩)
    have h := compare_energy θ (turn θ) (b := 1) hc (fun i j ↦ by
      rw [one_mul]
      exact turn_lower (hθ i) (hθ j) (by linarith [pi_pos]))
    simpa only [one_pow, one_mul, hS] using h
  have hy : energy (fun i ↦ (turn θ i : ℂ)) ≤ S^2 := by
    have h := compare_energy (turn θ) θ (b := 1) zero_le_one (fun i j ↦ by
      rw [one_mul, one_mul]
      exact abs_sin_sub_sin_le _ _)
    simpa only [one_pow, one_mul, hS] using h
  have hu : (n : ℝ) * (∑ i, (turn θ i)^2) ≤ 2*D := by
    rw [hD, show 2 * ((n:ℝ)/2 * ∑ i, (θ i)^2) = n * ∑ i, (θ i)^2 by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine sum_le_sum fun i _ ↦ ?_
    simpa only [turn, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x := θ i)) 2
  rw [tangent_real, tangent_imag, tangent_energy, hmean']
  have hz : 0 ≤ ∑ i, (turn θ i)^2 := by positivity
  exact ⟨by linarith only [hu,hx], by linarith only [hu,hz], by linarith only [hy,hz]⟩

theorem loss_estimates (_hτ : 0 ≤ τ) (hθ : ∀ i, |θ i| ≤ τ)
    (hS : energy (fun i ↦ (θ i : ℂ)) = S^2) (hD : D = (n:ℝ)/2 * ∑ i, (θ i)^2) :
    realEnergy (tangent (loss θ)) ≤ τ^2 * S^2 ∧
    imagEnergy (tangent (loss θ)) ≤ τ^2 * D/4 ∧
    energy (tangent (loss θ)) ≤ τ^2 * (S^2 + D/4) := by
  have hr : realEnergy (tangent (loss θ)) ≤ τ^2 * S^2 := by
    refine (tangent_real_le _).trans ?_
    have h := compare_energy (loss θ) θ (b := τ) zero_le_one (fun i j ↦ by
      rw [one_mul]
      exact loss_upper (hθ i) (hθ j))
    simpa only [one_pow, one_mul, hS] using h
  have hi : imagEnergy (tangent (loss θ)) ≤ τ^2 * D/4 := by
    refine (tangent_imag_le _).trans ?_
    rw [hD, show τ^2 * ((n:ℝ)/2 * ∑ i, (θ i)^2) / 4 =
      (n:ℝ)/2 * (τ^2/4 * ∑ i, (θ i)^2) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _ ↦ loss_point (hθ i)
  rw [← real_add_imag_energy]
  exact ⟨hr,hi,by linarith only [hr,hi]⟩

theorem angle_bounds_sharp (hτ : 0 ≤ τ) (hτ' : τ ≤ π/2) (hθ : ∀ i, |θ i| ≤ τ)
    (hmean : ∑ i, sin (θ i) = 0) (hs : 0 ≤ S)
    (hS : energy (fun i ↦ (θ i : ℂ)) = S^2) (hD : D = (n:ℝ)/2 * ∑ i, (θ i)^2) :
    √(cos τ ^ 2 * S^2 - D/2) - τ * √D/2 ≤ √(realEnergy (angleField θ)) ∧
    √(imagEnergy (angleField θ)) ≤ √(D/2) + τ*S ∧
    √(energy (angleField θ)) ≤ S + τ*√(S^2 + D/4) := by
  obtain ⟨hr,hi,he⟩ := turn_estimates hτ hτ' hθ hmean hS hD
  obtain ⟨hr',hi',he'⟩ := loss_estimates hτ hθ hS hD
  have hd : 0 ≤ D := by rw [hD]; positivity
  refine ⟨?_,?_,?_⟩
  · have hh : √(imagEnergy (tangent (loss θ))) ≤ τ * √D/2 := by
      apply (sqrt_le_iff).mpr
      refine ⟨by positivity, ?_⟩
      rw [div_pow, mul_pow, sq_sqrt hd]
      exact hi'.trans_eq (by ring)
    linarith only [sqrt_le_sqrt hr,angular_real θ,hh]
  · refine (angular_imag θ).trans (add_le_add (sqrt_le_sqrt hi) ?_)
    exact (sqrt_le_iff).mpr ⟨by positivity, by rw [mul_pow]; exact hr'⟩
  · refine (angular_energy θ).trans (add_le_add ((sqrt_le_iff).mpr ⟨hs,he⟩) ?_)
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rwa [mul_pow, sq_sqrt (by positivity)]

theorem angle_bounds (hτ : 0 ≤ τ) (hτ' : τ ≤ 0.078) (hθ : ∀ i, |θ i| ≤ τ)
    (hmean : ∑ i, sin (θ i) = 0) (hs : 0 ≤ S)
    (hS : energy (fun i ↦ (θ i : ℂ)) = S^2) (hD : D = (n:ℝ)/2 * ∑ i, (θ i)^2)
    (hd : D ≤ 0.509 * S^2) :
    √(cos τ ^ 2 * S^2 - D/2) - τ * √D/2 ≤ √(realEnergy (angleField θ)) ∧
    √(imagEnergy (angleField θ)) ≤ √(D/2) + τ*S ∧
    energy (angleField θ) ≤ ((1 + 1.4 * τ) * S)^2 := by
  obtain ⟨hr,hi,he⟩ := angle_bounds_sharp hτ (by linarith [pi_gt_three]) hθ hmean hs hS hD
  have hu : √(S^2+D/4) ≤ 1.4 * S :=
    (sqrt_le_iff).mpr ⟨by positivity, by linarith only [hd,sq_nonneg S]⟩
  refine ⟨hr,hi,(sqrt_le_iff.mp (he.trans ?_)).2⟩
  linarith only [mul_le_mul_of_nonneg_left hu hτ]

end Erdos1045.Spectral
