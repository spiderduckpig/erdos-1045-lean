module

public import Diameter.Defs
public import Diameter.FrozenSpectrum

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Finset
open Erdos1045.Spectral (w w_mul_nat norm_w hat hat_zero hat_translate energy energy_eq_sum inversion)

variable {m : ℕ} [NeZero m] {z : ZMod (2 * m) → ℂ}

theorem angular_gap (hp : ∀ i, z (i + m) = z i) :
    (((2 * m : ℕ) : ℝ) - 2) *
      ((∑ i, ‖z i‖ ^ 2) - ((2 * m : ℕ) : ℝ) * ‖hat z 0‖ ^ 2) ≤ energy z := by
  let N := ((2 * m : ℕ) : ℝ)
  have hk (k : ZMod (2 * m)) :
      2 * (N - 2) * ‖hat z k‖ ^ 2 ≤
        weight k * ‖hat z k‖ ^ 2 + if k = 0 then 2 * (N - 2) * ‖hat z 0‖ ^ 2 else 0 := by
    by_cases he : k = 0
    · simp [he, weight]
    rw [ite_eq_right he, add_zero]
    by_cases hf : Even k.val
    · exact mul_le_mul_of_nonneg_right (even_gap hf he) (sq_nonneg _)
    simp only [odd_zero hp k hf, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, le_refl]
  have h := sum_le_sum (s := univ) fun k _ => hk k
  rw [← mul_sum, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)] at h
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ N by unfold N; positivity)
  unfold N weight at hh
  rw [Erdos1045.Spectral.parseval, energy_eq_sum]
  linarith only [hh]

theorem angle_point (hp : ∀ i, z (i + m) = z i) (i : ZMod (2 * m)) :
    ((2 * m : ℕ) : ℝ) ^ 2 * ‖z i - hat z 0‖ ^ 2 ≤ 2 * Secant.harmonic m * energy z := by
  let u := fun k => if k = 0 then 0 else hat z k * w (i * k)
  have hu : (∑ k, u k) = z i - hat z 0 := by
    have he (k) : u k = hat z k * w (i * k) - if k = 0 then hat z 0 else 0 := by
      by_cases hk : k = 0 <;> simp [u, hk]
    simp only [he, sum_sub_distrib, inversion, sum_ite_eq', mem_univ, ite_true]
  have h₁ := norm_sum_le univ u
  rw [hu] at h₁
  have h₂ : (∑ k, ‖u k‖) ^ 2 ≤
      (∑ k : ZMod (2 * m), if Even k.val then (weight k)⁻¹ else 0) *
      ∑ k, weight k * ‖hat z k‖ ^ 2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _
    · intro k _
      split
      · exact inv_nonneg.mpr (weight₀ _)
      exact le_rfl
    · exact fun k _ => mul_nonneg (weight₀ _) (sq_nonneg _)
    intro k _
    by_cases he : k = 0
    · simp [u, he, weight]
    simp only [u, ite_eq_right he, norm_mul, norm_w, mul_one]
    by_cases hf : Even k.val
    · rw [ite_eq_left hf, ← mul_assoc, inv_mul_cancel₀ (weight_pos he).ne', one_mul]
    simp [odd_zero hp k hf]
  have hn₀ : 0 < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  apply (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans h₂)
    (sq_nonneg _)).trans_eq
  rw [even_reciprocal, energy_eq_sum]
  unfold weight
  field_simp

end Erdos1045.Frozen
