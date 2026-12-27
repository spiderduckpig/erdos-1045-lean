module

public import Diameter.Defs
public import Diameter.EvenKernelSum
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The second difference of the finite cosine kernel

The neighboring sine factors in the multiplier cancel in the second
difference. On writing the odd modes as 2r+1 the remaining weight is a
quadratic polynomial, including the two modes with zero weight.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.EvenTrial

open Finset Real Box Box.Green

variable {m j r : ℕ}

private theorem range_pairs (f : ℕ → ℝ) (m : ℕ) :
    ∑ l ∈ range (2 * m), f l = ∑ r ∈ range m, (f (2 * r) + f (2 * r + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

private theorem kernel_odd (m j : ℕ) :
    kernel (2 * m) j = ∑ r ∈ range m, gamma (2 * m) (2 * r + 1) / 2 *
      cos ((2 * (r : ℝ) + 1) * (b m * j)) := by
  let f := fun l : ℕ => gamma (2 * m) l / 2 * cos (wave (2 * m) l j)
  change (∑ l : Fin (2 * m), f l.val) = _
  rw [← sum_range f, range_pairs]
  refine sum_congr rfl fun r _ => ?_
  have ha : ¬active (2 * m) (2 * r) := by
    rintro ⟨⟨k, hk⟩, _⟩
    omega
  have hz : gamma (2 * m) (2 * r) = 0 := by rw [gamma, ite_eq_right ha]
  have he : wave (2 * m) (2 * r + 1) j = (2 * (r : ℝ) + 1) * (b m * j) := by
    unfold wave angle b
    push_cast
    ring
  unfold f
  rw [hz, zero_div, zero_mul, zero_add, he]

private theorem multiplier (hr : r < m) :
    gamma (2 * m) (2 * r + 1) * (cos ((2 * (r : ℝ) + 1) * b m) - cos (b m)) =
      -4 * sin (a m) ^ 2 / m * ((r : ℝ) * (m - 1 - (r : ℝ))) := by
  by_cases ha : active (2 * m) (2 * r + 1)
  · obtain ⟨_, hlo, hhi⟩ := ha
    have hm : 0 < m := by omega
    have h₁ := sin_angle_pos (by omega : 0 < 2 * r + 1 - 1) (by omega : 2 * r + 1 - 1 < 2 * m)
    have h₂ := sin_angle_pos (by omega : 0 < 2 * r + 1 + 1) (by omega : 2 * r + 1 + 1 < 2 * m)
    have hp : ((2 * (r : ℝ) + 1) * b m + b m) / 2 = angle (2 * m) (2 * r + 1 + 1) := by
      unfold angle b
      push_cast
      ring
    have hq : ((2 * (r : ℝ) + 1) * b m - b m) / 2 = angle (2 * m) (2 * r + 1 - 1) := by
      unfold angle b
      rw [Nat.add_sub_cancel]
      push_cast
      ring
    rw [cos_sub_cos, hp, hq, gamma, ite_eq_left ⟨⟨r, rfl⟩, hlo, hhi⟩, a]
    rw [Nat.add_sub_cancel] at h₁
    push_cast
    field_simp
    ring
  rw [gamma, ite_eq_right ha, zero_mul]
  have he : r = 0 ∨ r + 1 = m := by
    by_contra h
    exact ha ⟨⟨r, rfl⟩, by omega, by omega⟩
  rcases he with he | he
  · simp [he]
  · rw [← he, Nat.cast_add, Nat.cast_one]
    ring

private theorem mode_step (hj : 1 ≤ j) (hr : r < m) :
    gamma (2 * m) (2 * r + 1) / 2 * cos ((2 * (r : ℝ) + 1) * (b m * (j + 1 : ℕ))) -
    2 * cos (b m) * (gamma (2 * m) (2 * r + 1) / 2 *
      cos ((2 * (r : ℝ) + 1) * (b m * j))) +
    gamma (2 * m) (2 * r + 1) / 2 * cos ((2 * (r : ℝ) + 1) * (b m * (j - 1 : ℕ))) =
    -4 * sin (a m) ^ 2 / m * ((r : ℝ) * (m - 1 - (r : ℝ)) *
      cos ((2 * (r : ℝ) + 1) * (b m * j))) := by
  rw [Nat.cast_add, Nat.cast_sub hj, Nat.cast_one, mul_add (b m), mul_sub (b m), mul_one,
    mul_add _ (b m * j), mul_sub _ (b m * j), cos_add, cos_sub]
  linear_combination cos ((2 * (r : ℝ) + 1) * (b m * j)) * multiplier hr

private theorem normalize (M A B C S : ℝ) (hM : 0 < M) (hB : 0 < B)
    (he : 4 * B ^ 2 * S = -2 * M * C) :
    -4 * A ^ 2 / M * S = 2 * A ^ 2 * C / B ^ 2 := by
  field_simp
  nlinarith only [congrArg (fun x : ℝ => A ^ 2 * x) he]

/-- Inhomogeneous recurrence at all interior points of the half-period. -/
theorem kernel_recurrence (hj : 1 ≤ j) (hu : j < m) :
    kernel (2 * m) (↑(j + 1 : ℕ) : ℤ) - 2 * cos (b m) * kernel (2 * m) j +
    kernel (2 * m) (↑(j - 1 : ℕ) : ℤ) =
    2 * sin (a m) ^ 2 * cos (b m * j) / sin (b m * j) ^ 2 := by
  have hm : 0 < m := by omega
  have hs := grid_sin_pos hj hu
  rw [kernel_odd m (j + 1), kernel_odd m j, kernel_odd m (j - 1),
    mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  calc
    _ = -4 * sin (a m) ^ 2 / m * (∑ r ∈ range m, (r : ℝ) * (m - 1 - (r : ℝ)) *
        cos ((2 * (r : ℝ) + 1) * (b m * j))) := by
      rw [mul_sum]
      exact sum_congr rfl fun r hr => mode_step hj (mem_range.mp hr)
    _ = _ := normalize _ _ _ _ _ (by positivity) hs (grid_weighted_sum hj hu)

end Erdos1045.EvenTrial
