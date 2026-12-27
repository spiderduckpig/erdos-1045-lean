module

public import Diameter.FourierBounds
public import Diameter.OddBridgeDefs

/-!
# A half-step bound on the tail of the squared cosecants

Comparing the summand with the drop of cotangent across its own cell treats
odd and even orders at once. The endpoint at an opposite pair has half weight.
-/

@[expose] public section

noncomputable section

open Finset Real
open Erdos1045.Perimeter

namespace Erdos1045.Spectral

/-- Scalar prefix coefficient in the finite comparison range. -/
def bridgeC (n : ℕ) : ℝ :=
  if n % 4 = 3 then 3 / 2 + 13 / (2 * (n : ℝ))
  else if n % 4 = 0 ∧ n ≤ 256 then 1.43 else 1.5

/-- Prefix supported on the first quarter of the cyclic list. -/
def bridgeOmega (n : ℕ) (c : ℝ) (j : ℕ) : ℝ :=
  if j ≤ n / 4 then 1 + c * Real.sin (Perimeter.angle n j) ^ 2 else 0

/-- The normalized length of the symmetric prefix, including zero. -/
def bridgeU (n : ℕ) : ℝ := (2 * ((n / 4 : ℕ) : ℝ) + 1) / n

def halfAngle (n j : ℕ) : ℝ := Perimeter.angle n j + π / n / 2

def boundaryCot (n j : ℕ) : ℝ :=
  if 2 * j = n then 0 else Real.cos (halfAngle n j) / Real.sin (halfAngle n j)

theorem sin_half_pair (x d : ℝ) :
    sin (x - d) * sin (x + d) = sin x ^ 2 - sin d ^ 2 := by
  rw [sin_sub, sin_add]
  linear_combination (sin x)^2 * sin_sq_add_cos_sq d - (sin d)^2 * sin_sq_add_cos_sq x

theorem cot_drop {x a : ℝ} (hx : 0 < sin (x - a/2)) (hy : 0 < sin (x + a/2))
    (ha : 0 < sin a) :
    sin a / sin x ^ 2 ≤
      cos (x - a/2) / sin (x - a/2) - cos (x + a/2) / sin (x + a/2) := by
  have e : sin a = cos (x - a/2) * sin (x + a/2) - sin (x - a/2) * cos (x + a/2) := by
    nth_rw 1 [show a = (x + a/2) - (x - a/2) by ring, sin_sub]
    ring
  rw [div_sub_div _ _ hx.ne' hy.ne', ← e]
  exact div_le_div_of_nonneg_left ha.le (mul_pos hx hy)
    ((sin_half_pair x (a/2)).le.trans (sub_le_self _ (sq_nonneg _)))

variable {n : ℕ} [NeZero n]

theorem halfAngle_pos {j : ℕ} (hj : j ≤ n/2) (hn : 2 ≤ n) :
    0 < sin (halfAngle n j) := by
  have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h' : π / n < π := (div_lt_self pi_pos h)
  apply sin_pos_of_pos_of_lt_pi
  · unfold halfAngle Perimeter.angle
    positivity
  unfold halfAngle
  linarith only [angle_le hj, h']

omit [NeZero n] in
theorem halfAngle_pred {j : ℕ} (hj : 1 ≤ j) :
    halfAngle n (j-1) = Perimeter.angle n j - π / n / 2 := by
  unfold halfAngle Perimeter.angle
  rw [Nat.cast_sub hj, Nat.cast_one]
  ring

theorem halfAngle_reflect {j : ℕ} (hj : 1 ≤ j) (he : 2 * j = n) :
    halfAngle n j = π - halfAngle n (j-1) := by
  have he' : 2 * (j : ℝ) = n := by exact_mod_cast he
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  rw [halfAngle_pred hj]
  unfold halfAngle Perimeter.angle
  field_simp
  linarith only [he']

theorem weighted_cell {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n/2) :
    weight n j * (sin (Perimeter.angle n j))⁻¹ ^ 2 * sin (π / n) ≤
      boundaryCot n (j-1) - boundaryCot n j := by
  have hn : 2 ≤ n := by omega
  have h := halfAngle_pos (by omega : j - 1 ≤ n/2) hn
  rw [halfAngle_pred hj] at h
  have hsin : 0 < sin (π / n) := by
    simpa only [sine, Nat.cast_one, mul_one] using
      sine_pos (by decide : 0 < 1) (by omega : 1 < n)
  have hdrop := cot_drop h (halfAngle_pos hjn hn) hsin
  rw [← halfAngle_pred hj] at hdrop
  change sin (π / n) / sin (Perimeter.angle n j) ^ 2 ≤
    cos (halfAngle n (j-1)) / sin (halfAngle n (j-1)) -
    cos (halfAngle n j) / sin (halfAngle n j) at hdrop
  rw [weight, boundaryCot, boundaryCot, ite_eq_right (by omega : 2 * (j-1) ≠ n), inv_pow]
  rw [div_eq_mul_inv] at hdrop
  by_cases he : 2 * j = n
  · rw [ite_eq_left he, ite_eq_left he, sub_zero]
    rw [halfAngle_reflect hj he, cos_pi_sub, sin_pi_sub, neg_div] at hdrop
    linarith only [hdrop]
  rw [ite_eq_right he, ite_eq_right he, one_mul, mul_comm]
  exact hdrop

theorem boundaryCot_end (n : ℕ) [NeZero n] : boundaryCot n (n/2) = 0 := by
  unfold boundaryCot
  split
  · rfl
  next h =>
    have hn : (n : ℝ) ≠ 0 := NeZero.ne _
    have he : 2 * ((n/2 : ℕ) : ℝ) + 1 = n := by
      exact_mod_cast (show 2 * (n/2) + 1 = n by omega)
    have he' : halfAngle n (n/2) = π/2 := by
      unfold halfAngle Perimeter.angle
      field_simp
      linarith only [he]
    rw [he', cos_pi_div_two, zero_div]

theorem halfAngle_quarter (n : ℕ) :
    halfAngle n (n/4) = π * bridgeU n / 2 := by
  unfold halfAngle Perimeter.angle bridgeU
  ring

theorem cosecant_tail (hn : 4 ≤ n) :
    ∑ j ∈ Ioc (n/4) (n/2), weight n j * (sin (Perimeter.angle n j))⁻¹ ^ 2 ≤
      cos (π * bridgeU n / 2) / (sin (π * bridgeU n / 2) * sin (π / n)) := by
  have hs : 0 < sin (π / n) := by
    simpa only [sine, Nat.cast_one, mul_one] using
      sine_pos (by decide : 0 < 1) (by omega : 1 < n)
  rw [div_mul_eq_div_div, le_div_iff₀ hs, sum_mul]
  refine (sum_le_sum fun j hj ↦ weighted_cell
    (show 1 ≤ j by have := (mem_Ioc.mp hj).1; omega) (mem_Ioc.mp hj).2).trans_eq ?_
  rw [← Ico_add_one_add_one_eq_Ioc, ← sum_Ico_add' _ _ _ 1]
  simp only [Nat.add_sub_cancel]
  have h := sum_Ico_sub (boundaryCot n) (by omega : n/4 ≤ n/2)
  rw [sum_sub_distrib, boundaryCot_end, zero_sub, boundaryCot,
    ite_eq_right (by omega : 2 * (n/4) ≠ n), halfAngle_quarter] at h
  rw [sum_sub_distrib]
  linarith only [h]

end Erdos1045.Spectral
