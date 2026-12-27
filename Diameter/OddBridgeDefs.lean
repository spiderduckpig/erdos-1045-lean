module

public import Diameter.Defs
public import Diameter.PerimeterFlow

@[expose] public section

noncomputable section

namespace Erdos1045.OddCase

open Finset Perimeter
open scoped Real

/-- Squared chord multiplier of a mode relative to the first one. -/
def Q (n j l : ℕ) : ℝ :=
  (Real.sin (angle n (j * l)) / Real.sin (angle n j)) ^ 2

/-- Spectral coefficient of the residual weights, without the factor 2/n. -/
def H (n : ℕ) (ω : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑ j ∈ layers n, (weight n j - ω j) * Q n j l

/-- Weight of a prefix of short chords, extended by zero. -/
def shortWeight (n r : ℕ) (c : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j ≤ r then 1 + c j * Real.sin (angle n j) ^ 2 else 0

/-- The part of the entropy price used to bound the squared deviation. -/
def shortCharge (n r : ℕ) (c : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j ≤ r then c j * Real.sin (angle n j) * (2 + Real.sin (angle n j)) / 3 else 0

variable {n j l : ℕ} [NeZero n]

@[simp] theorem Q_zero (n j : ℕ) : Q n j 0 = 0 := by
  simp [Q, angle]

theorem Q_one (hj : j ∈ layers n) : Q n j 1 = 1 := by
  have hs := sin_angle_pos (mem_layers.mp hj).1 (mem_layers.mp hj).2
  simp [Q, hs.ne']

@[simp] theorem H_zero (n : ℕ) (ω : ℕ → ℝ) : H n ω 0 = 0 := by
  simp [H]

theorem H_one (ω : ℕ → ℝ) :
    H n ω 1 = ∑ j ∈ layers n, (weight n j - ω j) := by
  exact sum_congr rfl fun j hj ↦ by rw [Q_one hj, mul_one]

theorem Q_reflect (j : ℕ) (hl : l ≤ n) : Q n j (n - l) = Q n j l := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have h : angle n (j * (n - l)) = (j : ℝ) * π - angle n (j * l) := by
    unfold angle
    rw [Nat.cast_mul, Nat.cast_sub hl, Nat.cast_mul]
    field_simp
  unfold Q
  rw [h, Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub, div_pow,
    neg_sq, mul_pow, Real.cos_nat_mul_pi, ← pow_mul, mul_comm j, pow_mul]
  simp [div_pow]

theorem H_reflect (ω : ℕ → ℝ) (hl : l ≤ n) : H n ω (n - l) = H n ω l :=
  sum_congr rfl fun j _ ↦ by rw [Q_reflect j hl]

end Erdos1045.OddCase
