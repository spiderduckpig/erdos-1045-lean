module

public import Diameter.Defs
public import Diameter.TailMass

/-!
# The free angular difference on a half-periodic list
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Tail

open Finset Spectral

variable {n m : ℕ} [NeZero n] [NeZero m] {S : ℝ}

theorem omega_square (θ : Fin n → ℝ) :
    mean (fun i => omegaField θ i ^ 2) = (n : ℝ) ^ 2 * differenceMass θ := by
  have he : (∑ i, omegaField θ i ^ 2) =
      (n / 2 : ℝ) ^ 2 * ∑ i, forward (grid θ) i ^ 2 := by
    rw [mul_sum]
    refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun i => ?_
    change _ = _ * forward (grid θ) (ZMod.finEquiv n i) ^ 2
    rw [omegaField, mul_pow, forward, grid_apply, ← map_one (ZMod.finEquiv n),
      ← map_add, grid_apply]
  rw [mean, he, differenceMass]
  have hh := difference_energy (grid θ)
  linarith only [congrArg (fun x : ℝ => x * (n : ℝ) ^ 2) hh]

theorem omega_mean (θ : Fin n → ℝ) (hθ : energy (realList (grid θ)) ≤ S ^ 2) :
    mean (fun i => omegaField θ i ^ 2) ≤ 8 / (n : ℝ) * S ^ 2 := by
  rw [omega_square, differenceMass, mul_sum]
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hθ (by positivity : 0 ≤ 8 / (n : ℝ)))
  rw [energy_eq_sum, ← mul_assoc, show 8 / (n : ℝ) * (n / 2) = 4 by field_simp; norm_num,
    mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h₁ : sine n k.val ^ 2 ≤ sine n k.val := by
    rw [sq]
    exact mul_le_of_le_one_right (sine_nonneg k) (Real.sin_le_one _)
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans (sine_weight k)) (sq_nonneg (n : ℝ))
  rw [show (n : ℝ) ^ 2 * (4 * ((n : ℝ)⁻¹) ^ 2 *
        ((k.val : ℝ) * (n - (k.val : ℝ)))) =
        4 * ((k.val : ℝ) * (n - (k.val : ℝ))) by field_simp] at h₂
  rw [mul_pow, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)

theorem omega_zero (θ : Fin n → ℝ) : mean (omegaField θ) = 0 := by
  unfold omegaField
  rw [mean_mul, mean, sum_sub_distrib]
  have he : (∑ i, θ (i + 1)) = ∑ i, θ i := Equiv.sum_comp (Equiv.addRight 1) θ
  rw [he, sub_self, mul_zero, mul_zero]

theorem omega_period (θ : Fin (2 * m) → ℝ) (hp : ∀ i, θ (i + Word.half m) = θ i)
    (i : Fin (2 * m)) : omegaField θ (i + Word.half m) = omegaField θ i := by
  rw [omegaField, omegaField, add_right_comm i (Word.half m), hp, hp]

theorem omega_sup (θ : Fin (2 * m) → ℝ) (hp : ∀ i, θ (i + Word.half m) = θ i)
    (hS : 0 ≤ S) (hθ : energy (realList (grid θ)) ≤ S ^ 2) (i : Fin (2 * m)) :
    |omegaField θ i| ≤ 2 * S := by
  have hh : Word.half m ≠ 0 := by
    intro h
    have h' := congrArg Fin.val h
    rw [Word.val_half, Fin.val_zero] at h'
    exact NeZero.ne _ h'
  have hne : i ≠ i + Word.half m := by
    intro h
    exact hh (add_left_cancel ((Eq.symm h).trans (add_zero i).symm))
  have hsub : ({i, i + Word.half m} : Finset (Fin (2 * m))) ⊆ univ := subset_univ _
  have hb := sum_le_sum_of_subset_of_nonneg (f := fun j => omegaField θ j ^ 2)
    hsub (fun j _ _ => sq_nonneg _)
  rw [sum_pair hne, omega_period θ hp] at hb
  have ha := omega_mean θ hθ
  have hn : 0 < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [mean, ← div_eq_inv_mul, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hn] at ha
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ 2 * S)
  rw [sq_abs]
  linarith only [hb, ha]

end Erdos1045.Tail
