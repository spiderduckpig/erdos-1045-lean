module

public import Diameter.Defs
public import Diameter.FrozenStep
public import Diameter.SecantHarmonic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Diameter.BuildGroup0117

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Finset

variable {m : ℕ} [NeZero m]

/-- Bounding only the first eight reciprocals individually suffices for all orders. -/
theorem harmonic_bound (hm : 64 ≤ m) :
    2 * Secant.harmonic m ≤ (4.3 * kappa (2 * (m : ℝ))) ^ 2 := by
  rw [Secant.harmonic_eq_sum, mul_pow, kappa, Real.sq_sqrt (by positivity)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ m by omega)
  rw [sum_range_add]
  have h : (∑ i ∈ range k, 1 / ((9 + i : ℕ) : ℝ)) ≤ (k : ℝ) * (1 / 9) := by
    calc
      _ ≤ ∑ _ ∈ range k, (1 / 9 : ℝ) := by
        refine sum_le_sum fun i _ => one_div_le_one_div_of_le (by norm_num) ?_
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) i]
      _ = _ := by simp
  have h' : (∑ i ∈ range 9, 1 / (i : ℝ)) ≤ 3 := by norm_num [sum_range_succ]
  have h₀ : 55 ≤ (k : ℝ) := by exact_mod_cast (show 55 ≤ k by omega)
  push_cast at h ⊢
  linarith only [h, h', h₀]

/-- Scale-free control in the zero-mean gauge. -/
theorem point_zero_mean (hm : 64 ≤ m) {θ : Fin m → ℝ} (hz : ∑ j, θ j = 0)
    {S : ℝ} (hS : 0 ≤ S) (he : Secant.energy Secant.gridWeight θ ≤ 2 * S ^ 2)
    (i : Fin m) :
    2 * (m : ℝ) * |θ i| ≤ 4.3 * kappa (2 * (m : ℝ)) * S := by
  have h := Secant.point_grid hz i
  have hm' : 0 < (m : ℝ) := by positivity
  have hH := Secant.harmonic_nonneg m
  have hk : 0 ≤ kappa (2 * (m : ℝ)) := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow (4.3 * _)]
  calc
    _ ≤ (2 * (m : ℝ)) ^ 2 * (Secant.harmonic m / (2 * (m : ℝ)) ^ 2 * (2 * S ^ 2)) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left he (by positivity)))
        (sq_nonneg _)
    _ = 2 * Secant.harmonic m * S ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (harmonic_bound hm) (sq_nonneg _)

/-- Centering the angle list does not alter the pair energy. -/
theorem angle_shift (θ : Fin m → ℝ) (c : ℝ) :
    Secant.energy Secant.gridWeight (fun i => θ i - c) =
      Secant.energy Secant.gridWeight θ := by
  simp [Secant.energy]

omit [NeZero m] in
/-- A vanishing sine mean implies a small linear mean on the localized chart. -/
theorem angle_mean {θ : Fin m → ℝ} (hz : ∑ i, Real.sin (θ i) = 0)
    {τ : ℝ} (ht : ∀ i, |θ i| ≤ τ) :
    |∑ i, θ i| ≤ τ ^ 2 / 6 * ∑ i, |θ i| := by
  calc
    |∑ i, θ i| = |∑ i, (θ i - Real.sin (θ i))| := by rw [sum_sub_distrib, hz, sub_zero]
    _ ≤ ∑ i, |θ i - Real.sin (θ i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, τ ^ 2 / 6 * |θ i| := by
      refine sum_le_sum fun i _ => (Real.abs_sub_sin_le _).trans ?_
      rw [pow_succ, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (ht i) 2) (abs_nonneg _)) (by norm_num)
    _ = _ := (mul_sum _ _ _).symm

/-- Pointwise bound with the sine gauge, valid also for arbitrarily large orders. -/
theorem point_sine_mean (hm : 64 ≤ m) {θ : Fin m → ℝ} (hz : ∑ i, Real.sin (θ i) = 0)
    (ht : ∀ i, |θ i| ≤ 0.078) {S : ℝ} (hS : 0 ≤ S)
    (he : Secant.energy Secant.gridWeight θ ≤ 2 * S ^ 2)
    (hD : 2 * (m : ℝ) * (∑ i, θ i ^ 2) ≤ 0.509 * S ^ 2)
    (i : Fin m) : 2 * (m : ℝ) * |θ i| ≤ 4.32 * kappa (2 * (m : ℝ)) * S := by
  let c := (∑ i, θ i) / (m : ℝ)
  have hm' : 0 < (m : ℝ) := by positivity
  have hzero : ∑ i, (θ i - c) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hm'.ne').symm
  have hpt := point_zero_mean hm hzero hS ((angle_shift θ c).le.trans he) i
  have hb : ∑ i, |θ i| ≤ S := by
    have h₁ := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m => (1 : ℝ)) (fun j => |θ j|)
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sq_abs] at h₁
    exact (sq_le_sq₀ (sum_nonneg fun _ _ => abs_nonneg _) hS).mp
      (by linarith only [h₁, hD, sq_nonneg S])
  have hmean : 2 * (m : ℝ) * |c| ≤ 0.02 * S := by
    have hm₁ := angle_mean hz ht
    dsimp [c]
    rw [abs_div, abs_of_pos hm', mul_assoc, mul_div_cancel₀ _ hm'.ne']
    linarith only [hm₁, hb, hS]
  have hk := kappa_one (show 128 ≤ 2 * (m : ℝ) by exact_mod_cast (show 128 ≤ 2*m by omega))
  have hh : |θ i| ≤ |θ i - c| + |c| := by simpa using abs_add_le (θ i - c) c
  linarith only [hpt, hmean, mul_le_mul_of_nonneg_right hk hS,
    mul_le_mul_of_nonneg_left hh hm'.le]

end Erdos1045.Frozen
