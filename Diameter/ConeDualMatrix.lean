module

public import Diameter.ConeDualField
public import Diameter.FourierCone

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Real Perimeter Spectral

variable {n h : ℕ} [NeZero n] {z : Fin n → ℂ} {p q r C₂ : ℝ} {w : Dual}

/-- Dual positivity of a covariance block, including both exceptional
frequencies with their restricted feasible cones. -/
theorem MatrixCheck.apply (hc : MatrixCheck n h p q r) (hn : 4 ≤ n) (z : Fin n → ℂ) :
    0 ≤ p * covX z h + q * covZ z h + r * covY z h := by
  have hx := covX_nonneg z h
  have hy := covY_nonneg z h
  unfold MatrixCheck at hc
  split at hc
  · rename_i he
    subst h
    obtain ⟨h₁,h₂⟩ := cov_one (by omega : 1 < n) z
    rw [h₁,h₂]
    linarith only [mul_nonneg hc hy]
  · obtain ⟨hp,hr,hd⟩ := hc
    by_cases he : 2*h = n
    · rw [cov_half z he, mul_zero, add_zero]
      exact add_nonneg (mul_nonneg hp hx) (mul_nonneg hr hy)
    have hm := mul_le_mul (hd he) (covZ_sq_le z h) (sq_nonneg _) (by positivity)
    have hq : -(q * covZ z h) ≤ p * covX z h + r * covY z h := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [neg_sq, mul_pow]
      linarith only [hm, sq_nonneg (p * covX z h - r * covY z h)]
    linarith only [hq]

namespace Dual

def matrixTerm (w : Dual) (z : Fin n → ℂ) (C₂ : ℝ) (h : ℕ) : ℝ :=
  w.P n h C₂ * covX z h + w.Q n h C₂ * covZ z h + w.R n h C₂ * covY z h

def signedRows (w : Dual) (z : Fin n → ℂ) (h k : ℕ) : ℝ :=
  w.xiX k * rowX z h k + w.xiI k * rowI z h k

def signedLayer (w : Dual) (z : Fin n → ℂ) (k : ℕ) : ℝ :=
  w.xiX k * realPart z k + w.xiI k * imagPart z k

theorem signed_rows_sum (w : Dual) (hn : 4 ≤ n) (hg : Word.Gauge z) :
    (n:ℝ)/2 * (∑ k ∈ layers n, w.signedLayer z k) =
      (∑ k ∈ layers n, w.xiX k) * constantCost z +
        ∑ h ∈ layers n, ∑ k ∈ layers n, w.signedRows z h k := by
  rw [sum_comm (s := layers n) (t := layers n), Finset.sum_mul, ← sum_add_distrib, Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [signedLayer, mul_add, mul_left_comm, layer_real hn z hk,
    mul_left_comm _ (w.xiI k), layer_imag hn hg hk]
  simp only [signedRows, rowX, rowI, sum_add_distrib, ← Finset.mul_sum, constantCost]
  ring

theorem matrixTerm_eq (w : Dual) (z : Fin n → ℂ) (C₂ : ℝ) (h : ℕ) :
    w.matrixTerm z C₂ h =
      (if h = 2 then w.proj / 2 * cov z h 1 (-1) else 0) +
      w.radial h * rowX z h (n/2) - w.sWeight n h C₂ * rowI z h (n/2) +
      w.vWeight n h * covY z h - ∑ k ∈ layers n, w.signedRows z h k := by
  have hs :
      ∑ k ∈ layers n, w.signedRows z h k =
      (∑ k ∈ layers n, (w.xiX k * layerA n h k ^ 2 + w.xiI k * layerB n h k ^ 2)) * covX z h +
      (∑ k ∈ layers n, 2 * (w.xiX k + w.xiI k) * layerA n h k * layerB n h k) * covZ z h +
      (∑ k ∈ layers n, (w.xiX k * layerB n h k ^ 2 + w.xiI k * layerA n h k ^ 2)) * covY z h := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [signedRows, rowX, rowI, cov_eq]
    ring
  rw [matrixTerm, P, Q, R, hs, rowX, rowI, cov_eq, cov_eq, cov_eq]
  split <;> ring

end Dual

end Erdos1045.Cone
