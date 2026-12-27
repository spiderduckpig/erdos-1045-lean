module

public import Diameter.Defs
public import Diameter.FrozenAngle

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Finset Real
open Tail (mean grid realList)

variable {m : ℕ} [NeZero m] {θ : Fin (2 * m) → ℝ}

theorem zero_peak (hm : 64 ≤ m) (hp : ∀ i, θ (i + Word.half m) = θ i)
    (hz : mean θ = 0) (i : Fin (2 * m)) :
    ((2 * m : ℕ) : ℝ) * |θ i| ≤ 4.3 * kappa ((2 * m : ℕ) : ℝ) * aS θ := by
  let N := ((2 * m : ℕ) : ℝ)
  have hn : 128 ≤ N := by unfold N; exact_mod_cast (show 128 ≤ 2*m by omega)
  have ha := aS₀ θ
  have hκ : 0 ≤ kappa N := by linarith only [kappa_one hn]
  have h₁ := angle_point (periodic_list hp) (ZMod.finEquiv _ i)
  rw [mean_hat, hz, Complex.ofReal_zero, sub_zero, realList, Tail.grid_apply,
    Complex.norm_real, Real.norm_eq_abs, ← aS_sq] at h₁
  have h₂ : 2 * Secant.harmonic m ≤ (4.3 * kappa N) ^ 2 := by
    simpa only [N, Nat.cast_mul, Nat.cast_ofNat] using harmonic_bound hm
  change N * |θ i| ≤ 4.3 * kappa N * aS θ
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow (4.3 * _)]
  exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))

theorem zero_deficit (hm : 64 ≤ m) (hp : ∀ i, θ (i + Word.half m) = θ i)
    (hz : mean θ = 0) : aD θ ≤ 0.509 * aS θ ^ 2 := by
  have hn : (128 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 128 ≤ 2*m by omega)
  have h₁ := angular_gap (periodic_list hp)
  rw [mean_hat, hz, Complex.ofReal_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, sub_zero, list_sq] at h₁
  have hs : 0 ≤ ∑ i, θ i ^ 2 := by positivity
  rw [aD, aS_sq]
  linarith only [h₁, mul_le_mul_of_nonneg_right hn hs, hs]

theorem zero_rms (hm : 64 ≤ m) (hp : ∀ i, θ (i + Word.half m) = θ i)
    (hz : mean θ = 0) : RMS θ (1.01 * aS θ / ((2 * m : ℕ) : ℝ)) := by
  have ha := aS₀ θ
  refine ⟨by positivity, ?_⟩
  rw [div_pow, le_div_iff₀ (by positivity), mul_comm, aD_mean]
  linarith only [zero_deficit hm hp hz, sq_nonneg (aS θ)]

theorem zero_angle (hm : 64 ≤ m) (hp : ∀ i, θ (i + Word.half m) = θ i)
    (hz : mean θ = 0) (ha : aS θ ≤ 8 / ((2 * m : ℕ) : ℝ)) (i : Fin (2 * m)) :
    |θ i| ≤ 34.4 * kappa ((2 * m : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)^2 := by
  let N := ((2 * m : ℕ) : ℝ)
  have hn : 128 ≤ N := by unfold N; exact_mod_cast (show 128 ≤ 2*m by omega)
  have hN : 0 < N := by linarith
  have hκ : 0 ≤ kappa N := by linarith only [kappa_one hn]
  have h := zero_peak hm hp hz i
  change |θ i| ≤ 34.4 * kappa N / N^2
  change aS θ ≤ 8 / N at ha
  change N * |θ i| ≤ 4.3 * kappa N * aS θ at h
  rw [le_div_iff₀ (by positivity)] at ha ⊢
  linarith only [mul_le_mul_of_nonneg_right h hN.le, mul_le_mul_of_nonneg_left ha hκ]

end Erdos1045.Frozen
