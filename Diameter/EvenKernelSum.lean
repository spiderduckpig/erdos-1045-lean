module

public import Diameter.Defs
public import Diameter.BoxGreen
public import Mathlib.Tactic.LinearCombination
import Diameter.BuildAfterConeDualMatrix

/-!
# A finite trigonometric sum on the odd frequencies

Two finite differences of the quadratic weight reduce the sum to its
endpoint terms. The constant remainder has vanishing cosine sum.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.EvenTrial

open Finset Real Box.Green

variable {m j : ℕ}

theorem grid_angle_pos (hj : 0 < j) (hu : j < m) : 0 < b m * j := by
  have := hj.trans hu
  unfold b
  positivity

theorem grid_angle_lt (hu : j < m) : b m * j < π := by
  have hm : 0 < m := by omega
  rw [b, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hu) pi_pos

theorem grid_sin_pos (hj : 0 < j) (hu : j < m) : 0 < sin (b m * j) :=
  sin_pos_of_pos_of_lt_pi (grid_angle_pos hj hu) (grid_angle_lt hu)

private theorem sin_step (r t : ℝ) :
    sin (2 * (r + 1) * t) - sin (2 * r * t) = 2 * sin t * cos ((2 * r + 1) * t) := by
  rw [sin_sub_sin, show (2 * (r + 1) * t - 2 * r * t) / 2 = t by ring,
    show (2 * (r + 1) * t + 2 * r * t) / 2 = (2 * r + 1) * t by ring]

private theorem cos_step (r t : ℝ) :
    cos (2 * r * t - t) - cos ((2 * r + 1) * t) = 2 * sin (2 * r * t) * sin t := by
  rw [cos_sub_cos, show (2 * r * t - t + (2 * r + 1) * t) / 2 = 2 * r * t by ring,
    show (2 * r * t - t - (2 * r + 1) * t) / 2 = -t by ring, sin_neg]
  ring

private def flux (M t r : ℝ) : ℝ :=
  2 * sin t * (r - 1) * (M - r) * sin (2 * r * t) -
    (2 * r - M) * cos (2 * r * t - t)

private theorem flux_diff (M t r : ℝ) :
    flux M t (r + 1) - flux M t r =
      4 * sin t ^ 2 * (r * (M - 1 - r) * cos ((2 * r + 1) * t)) -
      2 * cos ((2 * r + 1) * t) := by
  unfold flux
  rw [show 2 * (r + 1) * t - t = (2 * r + 1) * t by ring,
    sub_eq_iff_eq_add.mp (sin_step r t), sub_eq_iff_eq_add.mp (cos_step r t)]
  ring

private theorem weighted_sum (m : ℕ) (t : ℝ) (hs : sin t ≠ 0)
    (hs' : sin (2 * m * t) = 0) (hc' : cos (2 * m * t) = 1) :
    4 * sin t ^ 2 * (∑ r ∈ range m, (r : ℝ) * (m - 1 - (r : ℝ)) *
      cos ((2 * (r : ℝ) + 1) * t)) = -2 * m * cos t := by
  have hz : (∑ r ∈ range m, cos ((2 * (r : ℝ) + 1) * t)) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hs)
    rw [mul_zero, mul_sum]
    have h := sum_range_sub (fun r : ℕ => sin (2 * (r : ℝ) * t)) m
    simp only [Nat.cast_add, Nat.cast_one, sin_step, Nat.cast_zero, mul_zero, zero_mul,
      sin_zero, hs', sub_zero] at h
    exact h
  have he : flux m t m - flux m t 0 = -2 * m * cos t := by
    unfold flux
    rw [cos_sub, hc', hs']
    simp only [mul_zero, zero_mul, zero_sub, cos_neg, sin_zero]
    ring
  have h := sum_range_sub (fun r : ℕ => flux m t r) m
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, flux_diff, sum_sub_distrib,
    ← mul_sum, hz, mul_zero, sub_zero] at h
  exact h.trans he

theorem grid_weighted_sum (hj : 1 ≤ j) (hu : j < m) :
    4 * sin (b m * j) ^ 2 * (∑ r ∈ range m, (r : ℝ) * (m - 1 - (r : ℝ)) *
      cos ((2 * (r : ℝ) + 1) * (b m * j))) = -2 * m * cos (b m * j) := by
  have hm : 0 < m := by omega
  have ht : 2 * (m : ℝ) * (b m * j) = (j : ℝ) * (2 * π) := by
    unfold b
    field_simp
  exact weighted_sum m _ (grid_sin_pos hj hu).ne'
    (by rw [ht, mul_left_comm, sin_two_mul, sin_nat_mul_pi, mul_zero, zero_mul])
    (by rw [ht, cos_nat_mul_two_pi])

end Erdos1045.EvenTrial
