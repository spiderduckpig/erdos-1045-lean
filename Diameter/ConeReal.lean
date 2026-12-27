module

public import Diameter.ConeControl

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Real Perimeter

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

omit [NeZero n] in
private theorem weighted_schwarz (a b : ℕ → Fin n → ℝ) :
    (∑ k ∈ layers n, weight n k * ∑ i, a k i * b k i)^2 ≤
      (∑ k ∈ layers n, weight n k * ∑ i, (a k i)^2) *
      (∑ k ∈ layers n, weight n k * ∑ i, (b k i)^2) := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun k _ => mul_nonneg (weight_pos n k).le (sum_nonneg fun _ _ => sq_nonneg _)
  · exact fun k _ => mul_nonneg (weight_pos n k).le (sum_nonneg fun _ _ => sq_nonneg _)
  · intro k _
    have h := sum_mul_sq_le_sq_mul_sq univ (a k) (b k)
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (weight n k))]

omit [NeZero n] in
private theorem weighted_triangle (a b : ℕ → Fin n → ℝ) {M Z : ℝ}
    (ha : (∑ k ∈ layers n, weight n k * ∑ i, (a k i)^2) = M)
    (hb : (∑ k ∈ layers n, weight n k * ∑ i, (b k i)^2) ≤ 0.036 * Z)
    (hm : 0 ≤ M) (hz : 0 ≤ Z) :
    (∑ k ∈ layers n, weight n k * ∑ i, (a k i - b k i)^2) ≤
      (√M + 0.19 * √Z)^2 := by
  have h := weighted_schwarz a b
  rw [ha] at h
  have hab : -(∑ k ∈ layers n, weight n k * ∑ i, a k i * b k i) ≤ 0.19 * √M * √Z := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [neg_sq, mul_pow, mul_pow, sq_sqrt hm, sq_sqrt hz]
    linarith only [h, mul_le_mul_of_nonneg_left hb hm, mul_nonneg hm hz]
  have he (k : ℕ) :
      weight n k * (∑ i, (a k i - b k i)^2) =
      weight n k * (∑ i, (a k i)^2) + weight n k * (∑ i, (b k i)^2) -
      2 * (weight n k * (∑ i, a k i * b k i)) := by
    simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    ring
  simp only [he, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum]
  linarith only [ha, hb, hab, sq_sqrt hm, sq_sqrt hz, hz]

theorem realSum_bound (hr : RadiusBounds z) (ha : AngleBounds z) :
    realSum z ≤ (√(deviationSum z) + 0.19 * √(angularTotal z))^2 := by
  let a (k : ℕ) (i : Fin n) := ‖ratio z k i‖ - 1
  let b (k : ℕ) (i : Fin n) := ‖ratio z k i‖ - (ratio z k i).re
  have he (k : ℕ) (i : Fin n) : (ratio z k i).re - 1 = a k i - b k i := by
    unfold a b
    ring
  unfold realSum realPart
  simp only [he]
  apply weighted_triangle a b rfl _ (deviationSum_nonneg z) (angularTotal_nonneg z)
  rw [angularTotal, ← mul_assoc, show (0.036:ℝ) * 2 = 0.072 by norm_num, Finset.mul_sum]
  apply sum_le_sum
  intro k hk
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (weight_pos n k).le
  rw [angular, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact (sq (b k i)).le.trans (mul_le_mul_of_nonneg_right
    (angular_point (hr k hk i).2 (ha k hk i)) (sub_nonneg.mpr (Complex.re_le_norm _)))

end Erdos1045.Cone
