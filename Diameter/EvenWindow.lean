module

public import Diameter.Defs
public import Diameter.EvenCotangent
public import Diameter.BoxWindow

/-!
# Kernel monotonicity from three endpoint estimates

In the near range a nonnegative last value suffices by the Wronskian.
In the far range a sufficiently negative first value gives a nonnegative
initial difference. The recurrence propagates it by convexity.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.EvenTrial

open Finset Real Box Box.Green

variable {m i j : ℕ}

theorem kernel_backwards (hm : 0 < m) (hij : i ≤ j) (hj : j ≤ h m)
    (hk : 0 ≤ kernel (2 * m) j) : kernel (2 * m) j ≤ kernel (2 * m) i := by
  apply le_of_mul_le_mul_left _ (quarter_cos_pos hm hj)
  exact (mul_le_mul_of_nonneg_right (quarter_cos_le hm hij hj) hk).trans (kernel_ratio hm hij hj)

private theorem first_angle (hm : 0 < m) : π / 4 ≤ b m * (m / 4 + 1 : ℕ) := by
  have h₁ : (m : ℝ) ≤ 4 * ((m / 4 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ 4 * (m / 4 + 1) by omega)
  rw [b, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₁ pi_pos.le]

private theorem kernel_nonpos (hm : 15 ≤ m) (hi : m / 4 + 1 ≤ j) (hj : j ≤ h m)
    (hk : kernel (2 * m) ((m / 4 + 1 : ℕ) : ℤ) ≤ -0.17) : kernel (2 * m) j ≤ 0 := by
  have hm₀ : 0 < m := by omega
  apply le_of_mul_le_mul_left _ (quarter_cos_pos hm₀ (hi.trans hj))
  rw [mul_zero]
  exact (kernel_ratio hm₀ hi hj).trans
    (mul_nonpos_of_nonneg_of_nonpos (quarter_cos_pos hm₀ hj).le (hk.trans (by norm_num)))

private theorem kernel_convex (hm : 0 < m) (hj : j + 1 ≤ h m)
    (hk : kernel (2 * m) ((j + 1 : ℕ) : ℤ) ≤ 0) :
    kernel (2 * m) ((j + 1 : ℕ) : ℤ) - kernel (2 * m) j ≤
      kernel (2 * m) ((j + 1 + 1 : ℕ) : ℤ) - kernel (2 * m) ((j + 1 : ℕ) : ℤ) := by
  have he := kernel_recurrence (by omega : 1 ≤ j + 1)
    (show j + 1 < m by unfold h at hj; omega)
  rw [Nat.add_sub_cancel] at he
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (cos_le_one (b m))) hk
  have h₂ : 0 ≤ 2 * sin (a m) ^ 2 * cos (b m * (j + 1 : ℕ)) / sin (b m * (j + 1 : ℕ)) ^ 2 :=
    div_nonneg (mul_nonneg (by positivity) (quarter_cos_pos hm hj).le) (sq_nonneg _)
  linarith only [he, h₁, h₂]

theorem kernel_increasing (hm : 15 ≤ m) (hi : m / 4 + 1 ≤ i) (hij : i ≤ j) (hj : j ≤ h m)
    (hk : kernel (2 * m) ((m / 4 + 1 : ℕ) : ℤ) ≤ -0.17) :
    kernel (2 * m) i ≤ kernel (2 * m) j := by
  have hm₀ : 0 < m := by omega
  have hs (k : ℕ) (hk₀ : m / 4 + 1 ≤ k) (hk₁ : k ≤ h m) :
      kernel (2 * m) k ≤ kernel (2 * m) ((k + 1 : ℕ) : ℤ) := by
    induction k, hk₀ using Nat.le_induction with
    | base => exact kernel_first_step hm (first_angle hm₀) (by unfold h; omega) hk
    | succ k h₀ ih =>
      have h₁ := kernel_nonpos hm (le_trans h₀ (Nat.le_succ _)) hk₁ hk
      exact sub_nonneg.mp ((sub_nonneg.mpr (ih (by omega))).trans (kernel_convex hm₀ hk₁ h₁))
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (hs j (hi.trans hij) (by omega))

/-- Endpoint criteria for all the signs and monotonicity used in the window argument. -/
theorem kernel_test (hm : 15 ≤ m)
    (hnear : 0 ≤ kernel (2 * m) (((m - 1) / 12 : ℕ) : ℤ))
    (hfirst : kernel (2 * m) ((m / 4 + 1 : ℕ) : ℤ) ≤ -0.17)
    (hlast : kernel (2 * m) (((5 * m - 1) / 12 : ℕ) : ℤ) < -0.083) :
    KernelTest m := by
  have hm₀ : 0 < m := by omega
  have hpos (i : ℕ) (hi : 12 * i < m) : 0 ≤ kernel (2 * m) i :=
    hnear.trans (kernel_backwards hm₀ (by omega) (by unfold h; omega) hnear)
  refine ⟨?_, hpos, ?_, ?_⟩
  · intro j hj
    unfold Far at hj
    exact lt_of_le_of_lt (kernel_increasing hm (by omega) (by omega)
      (by unfold h; omega) hfirst) hlast
  · intro i j hij hj
    exact kernel_backwards hm₀ hij (by unfold h; omega) (hpos j hj)
  · intro i j hi hj hij
    unfold Far at hi hj
    exact kernel_increasing hm (by omega) hij (by unfold h; omega) hfirst

end Erdos1045.EvenTrial
