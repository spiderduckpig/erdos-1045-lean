module

public import Diameter.Defs
public import Diameter.BoxPolar
public import Diameter.BoxWord
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Diameter.BuildAfterGraphNearby

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Real Finset

/-- Residual after taking one linear combination of the third harmonic. -/
def residual (m : ℕ) (p q : ℝ) (j : ℤ) : ℝ :=
  p * cos (wave (2 * m) 3 j) + q * sin (wave (2 * m) 3 j) - 2 * kernel (2 * m) j

def J (m : ℕ) (p q : ℝ) : ℝ :=
  amplitude (2 * m) / ((2 * m : ℕ) : ℝ) * ∑ j : Fin (2 * m), |residual m p q j.val|

def zeta (m : ℕ) (L : ℝ) : ℝ :=
  4 * amplitude (2 * m) * kernel (2 * m) 0 / ((2 * m : ℕ) : ℝ) -
    L / (4 * ((2 * m : ℕ) : ℝ) * amplitude (2 * m))

variable {m : ℕ} [NeZero m]

theorem wave_add_period {n : ℕ} [NeZero n] (l : ℕ) (j : ℤ) :
    wave n l (j + (n : ℤ)) = wave n l j + (l : ℝ) * (2 * π) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  unfold wave angle
  push_cast
  field_simp

theorem residual_periodic (p q : ℝ) (j : ℤ) :
    residual m p q (j + (↑(2 * m : ℕ) : ℤ)) = residual m p q j := by
  rw [residual, residual, wave_add_period, cos_add_nat_mul_two_pi,
    sin_add_nat_mul_two_pi, kernel_periodic (NeZero.pos m)]

omit [NeZero m] in
theorem residual_reflect (p q : ℝ) (j : ℤ) :
    residual m p q (-j) = residual m p (-q) j := by
  rw [residual, residual, kernel_neg, show wave (2 * m) 3 (-j) = -wave (2 * m) 3 j by
    simp [wave], cos_neg, sin_neg, mul_neg, neg_mul]

theorem residual_sub (p q : ℝ) (i j : Fin (2 * m)) :
    residual m p q (i - j).val = residual m p q ((i.val : ℤ) - j.val) := by
  rw [Fin.intCast_val_sub_eq_sub_add_ite]
  split
  · rw [Nat.cast_zero, add_zero]
  · rw [residual_periodic]

theorem J_neg (p q : ℝ) : J m p (-q) = J m p q := by
  unfold J
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (Fin (2 * m))) _ _ fun i => ?_
  change |residual m p (-q) (i.val : ℤ)| = |residual m p q (-i).val|
  rw [← zero_sub i, residual_sub, Fin.val_zero, Nat.cast_zero, zero_sub, residual_reflect]

theorem residual_dot {n : ℕ} (f : Fin n → ℝ) (l : ℕ) (p q θ R : ℝ)
    (hc : ∑ j, cos (wave n l j.val) * f j = R * cos θ)
    (hs : ∑ j, sin (wave n l j.val) * f j = -(R * sin θ)) (i : Fin n) :
    (∑ j, (p * cos (wave n l ((i.val : ℤ) - j.val)) +
          q * sin (wave n l ((i.val : ℤ) - j.val))) * f j) =
      R * (p * cos (θ + wave n l i.val) + q * sin (θ + wave n l i.val)) := by
  simp only [wave_sub, cos_sub, sin_sub, mul_add, mul_sub, add_mul, sub_mul, mul_assoc,
    sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hc, hs, cos_add, sin_add]
  ring

theorem T_full (f : Fin (2 * m) → ℝ) (i : Fin (2 * m)) :
    ((2 * m : ℕ) : ℝ) * T f i =
      ∑ j, 2 * kernel (2 * m) ((i.val : ℤ) - j.val) * f j := by
  have hn : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast NeZero.pos (2 * m)
  rw [T, potential, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold matrix
  field_simp

/-- Dual lower and upper tests for the potential from a common phase. -/
theorem support {f : Fin (2 * m) → ℝ} (hf : IsSign (amplitude (2 * m)) f) :
    ∃ θ : ℝ, ∀ (i : Fin (2 * m)) (p q : ℝ),
      |√(power f 3) * (p * cos (θ + wave (2 * m) 3 i.val) +
          q * sin (θ + wave (2 * m) 3 i.val)) - T f i| ≤ J m p q := by
  obtain ⟨θ, hc, hs⟩ := polar f 3
  have hn : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast NeZero.pos (2 * m)
  have ha := amplitude_pos (n := 2 * m) (by have := NeZero.pos m; omega)
  refine ⟨θ, fun i p q => ?_⟩
  apply le_of_mul_le_mul_left _ hn
  rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, mul_sub, ← mul_assoc,
    ← residual_dot f 3 p q θ _ hc hs i, T_full, ← sum_sub_distrib]
  have hJ : ((2 * m : ℕ) : ℝ) * J m p q =
      ∑ j : Fin (2 * m), amplitude (2 * m) * |residual m p q ((i.val : ℤ) - j.val)| := by
    unfold J
    rw [← mul_assoc, mul_div_cancel₀ _ hn.ne', mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j => ?_
    simp only [Equiv.subLeft_apply, residual_sub]
  rw [hJ]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← sub_mul, abs_mul, mul_comm]
  have ht : |f j| = amplitude (2 * m) := by
    rcases hf j with h|h <;> simp [h, abs_of_pos ha]
  rw [ht]
  exact le_rfl

end Erdos1045.Box
