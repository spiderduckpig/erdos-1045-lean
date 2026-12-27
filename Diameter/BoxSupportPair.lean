module

public import Diameter.Defs
public import Diameter.BoxSupport
public import Diameter.BoxResponse
import Diameter.BuildGroup0362

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green

open Real Finset

def sample (m : ℕ) (u : ℝ) (j : ℕ) : ℝ :=
  max |cos (3 * (b m * j)) - 2 * (kernel (2 * m) j / scale m)| (u * |sin (3 * (b m * j))|)

theorem abs_add_pair (x y : ℝ) :
    |x + y| + |x - y| = 2 * max |x| |y| := by
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right h]
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy] at h ⊢
      obtain ⟨hl, hu⟩ := abs_le.mp h
      rw [abs_of_nonneg (by linarith : 0 ≤ x + y), abs_of_nonpos (by linarith : x - y ≤ 0)]
      ring
    · rw [abs_of_nonpos hy] at h ⊢
      obtain ⟨hl, hu⟩ := abs_le.mp h
      rw [abs_of_nonpos (by linarith : x + y ≤ 0), abs_of_nonneg (by linarith : 0 ≤ x - y)]
      ring
  · rw [max_eq_left h]
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx] at h ⊢
      obtain ⟨hl, hu⟩ := abs_le.mp h
      rw [abs_of_nonneg (by linarith : 0 ≤ x + y), abs_of_nonneg (by linarith : 0 ≤ x - y)]
      ring
    · rw [abs_of_nonpos hx] at h ⊢
      obtain ⟨hl, hu⟩ := abs_le.mp h
      rw [abs_of_nonpos (by linarith : x + y ≤ 0), abs_of_nonpos (by linarith : x - y ≤ 0)]
      ring

variable {m j : ℕ}

theorem residual_half (hm : 0 < m) (p q : ℝ) (j : ℤ) :
    residual m p q (j + m) = -residual m p q j := by
  have hw : wave (2 * m) 3 (j + m) = wave (2 * m) 3 j + ((3 : ℕ) : ℝ) * π := by
    rw [← wave_half hm]
    simp [wave, mul_add]
  rw [residual, residual, hw, cos_add_nat_mul_pi, sin_add_nat_mul_pi, kernel_antiperiodic hm]
  ring

theorem residual_scaled (hm : 2 ≤ m) (u : ℝ) (j : ℕ) :
    residual m (scale m) (scale m * u) j = scale m *
      ((cos (3 * (b m * j)) - 2 * (kernel (2 * m) j / scale m)) +
        u * sin (3 * (b m * j))) := by
  have hp := green_scale_pos hm
  rw [residual, wave_eq, Nat.cast_ofNat]
  generalize cos (3 * (b m * j)) = x
  generalize sin (3 * (b m * j)) = y
  field_simp
  ring

theorem residual_pair (hm : 2 ≤ m) {u : ℝ} (hu : 0 ≤ u) (hj : j ≤ m) :
    |residual m (scale m) (scale m * u) j| +
      |residual m (scale m) (scale m * u) (↑(m - j) : ℤ)| =
        2 * scale m * sample m u j := by
  have hp := green_scale_pos hm
  rw [Nat.cast_sub hj, sub_eq_neg_add, residual_half (by omega), abs_neg,
    residual_reflect, ← mul_neg, residual_scaled hm, residual_scaled hm, abs_mul,
    abs_mul, abs_of_pos hp, ← mul_add, neg_mul, ← sub_eq_add_neg, abs_add_pair,
    abs_mul, abs_of_nonneg hu, sample]
  ring

theorem residual_half_sum (hm : 2 ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    ∑ j ∈ range m, |residual m (scale m) (scale m * u) j| =
      |residual m (scale m) (scale m * u) 0| + 2 * scale m * starred m (sample m u) := by
  have hr := split_quarter (show 0 < m by omega)
    (fun j => |residual m (scale m) (scale m * u) j|)
  simp only [Nat.cast_zero] at hr
  have he : (∑ j ∈ Icc 1 (h m), (|residual m (scale m) (scale m * u) j| +
      |residual m (scale m) (scale m * u) (↑(m - j) : ℤ)|)) =
      2 * scale m * ∑ j ∈ Icc 1 (h m), sample m u j := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => residual_pair hm hu ?_
    simp only [mem_Icc, h] at hj
    omega
  rw [hr, he, starred, mul_add, ← add_assoc]
  split
  next hpar =>
    rw [Nat.even_iff] at hpar
    have ht := residual_pair hm hu (show m / 2 ≤ m by omega)
    rw [show m - m / 2 = m / 2 by omega] at ht
    linarith only [ht]
  next => ring

theorem J_split (hm : 2 ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    J m (scale m) (scale m * u) =
      2 * (amplitude (2 * m) / ((2 * m : ℕ) : ℝ)) *
        |residual m (scale m) (scale m * u) 0| +
      rho m * scale m * (b m * starred m (sample m u)) := by
  have he : ∀ j : ℕ, |residual m (scale m) (scale m * u) (↑(m + j) : ℤ)| =
      |residual m (scale m) (scale m * u) j| := by
    intro j
    rw [Nat.cast_add, add_comm (m : ℤ), residual_half (by omega), abs_neg]
  have hh : (∑ j : Fin (2 * m), |residual m (scale m) (scale m * u) j.val|) =
      2 * ∑ j ∈ range m, |residual m (scale m) (scale m * u) j| := by
    rw [← sum_range (fun j => |residual m (scale m) (scale m * u) j|)]
    conv_lhs => arg 1; rw [two_mul]
    rw [sum_range_add]
    simp only [he, two_mul (∑ j ∈ range m, |residual m (scale m) (scale m * u) j|)]
  have hA : rho m * b m = 4 * (amplitude (2 * m) / ((2 * m : ℕ) : ℝ)) := by
    have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    unfold rho b
    push_cast
    field_simp
    ring
  rw [J, hh, residual_half_sum hm hu]
  linear_combination -(scale m * starred m (sample m u)) * hA

end Erdos1045.Box.Green
