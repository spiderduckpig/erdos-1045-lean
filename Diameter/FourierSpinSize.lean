module

public import Diameter.FourierSpinNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Chord energy in the linear mean gauge

The sine field need not be centered. Its mean is bounded using the
pointwise Taylor error and the angular second moment.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral

open Real Finset
open Tail (ratios realList)
open Frozen (sizeSq)

variable {n : ℕ} [NeZero n] {θ : ZMod n → ℝ} {S : ℝ}

namespace SpinBounds

theorem sine_mean (h : SpinBounds θ S) (hs : S ≤ 0.0625) :
    (∑ i, turn θ i)^2 ≤ 0.001^2 * ((n:ℝ) * ∑ i, θ i ^ 2) := by
  have hh := sum_square_le (fun i ↦ θ i - sin (θ i))
  rw [sum_sub_distrib, h.mean, zero_sub, neg_sq] at hh
  refine hh.trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have h₁ : |θ i - sin (θ i)| ≤ 0.001 * |θ i| := by
    refine (Real.abs_sub_sin_le _).trans ?_
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) (h.angle_limit hs i) 2
    linarith only [mul_le_mul_of_nonneg_right h₂ (abs_nonneg (θ i)), abs_nonneg (θ i)]
  simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2

theorem sine_bound (h : SpinBounds θ S) (hs : S ≤ 0.0625) :
    √(energy (tangent (turn θ))) ≤ 1.001*S := by
  have ht : energy (fun i ↦ (turn θ i : ℂ)) ≤ S^2 := by
    have hc := compare_energy (turn θ) θ (b := 1) zero_le_one (fun i j ↦ by
      rw [one_mul, one_mul]
      exact abs_sin_sub_sin_le _ _)
    simpa only [one_pow, one_mul] using hc.trans_eq (by rw [one_pow, one_mul]; exact h.energy_eq)
  have hS := h.nonneg
  apply (sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  rw [tangent_energy]
  linarith only [ht, h.sine_mean hs, h.mass, sq_nonneg S,
    show 0 ≤ ∑ i, (turn θ i)^2 by positivity]

theorem angle_size (h : SpinBounds θ S) (hs : S ≤ 0.0625) :
    sizeSq (ratios (angleField θ)) ≤ (0.063:ℝ)^2 := by
  have he := (loss_estimates (by norm_num : (0:ℝ) ≤ 0.002125) (h.angle_limit hs)
    h.energy_eq rfl).2.2
  have hS := h.nonneg
  have hl : √(energy (tangent (loss θ))) ≤ 0.003*S := by
    apply (sqrt_le_iff).mpr
    exact ⟨by positivity, by linarith only [he,h.mass,sq_nonneg S]⟩
  rw [Tail.sizeSq_ratios]
  exact (sqrt_le_iff.mp (show √(energy (angleField θ)) ≤ 0.063 by
    linarith only [angular_energy θ, h.sine_bound hs, hl, hs])).2

end SpinBounds

end Erdos1045.Spectral
