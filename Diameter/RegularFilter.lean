module

public import Diameter.Defs
public import Diameter.FiltersRates
public import Diameter.FiltersInput
public import Diameter.TailTransverse
import Diameter.BuildGroup0270

/-!
# Spectral estimates for the sign-field filter

The first two real harmonics make no contribution to the operator. Removing
these frequencies before applying Cauchy–Schwarz recovers their full mass
in the potential bound.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

open Finset Spectral
open Tail (mean realList grid first)

variable {n : ℕ} [NeZero n] {G H : ℝ}

private def residual (f : Fin n → ℝ) (k : ZMod n) : ℝ :=
  if k = 1 ∨ k = -1 then 0 else ‖hat (realList (grid f)) k‖

private theorem residual_sum (hn : 3 ≤ n) (f : Fin n → ℝ) :
    ∑ k, residual f k ^ 2 = mean (fun i => f i ^ 2) - 2 * ‖first f‖ ^ 2 := by
  let r (k : ZMod n) := ‖hat (realList (grid f)) k‖ ^ 2 - residual f k ^ 2
  have he := Tail.first_band_sum hn r (fun k hk hk' => by simp [r, residual, hk, hk'])
  have hr : r 1 + r (-1) = 2 * ‖first f‖ ^ 2 := by
    rw [Tail.first_eq_hat]
    simp only [r, residual, or_true, true_or, ite_true, zero_pow (by decide : 2 ≠ 0),
      sub_zero, Tail.realList_neg, RCLike.norm_conj, two_mul]
  rw [hr] at he
  unfold r at he
  rw [sum_sub_distrib, ← Tail.mean_sq] at he
  linarith only [he]

private theorem gamma_first_zero (hn : 3 ≤ n) (he : Even n) (k : ZMod n)
    (hk : k = 1 ∨ k = -1) : Box.gamma n k.val = 0 := by
  have h₁ : Box.gamma n (1 : ZMod n).val = 0 := by
    have hval : (1 : ZMod n).val = 1 := by
      simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (show 1 < n by omega)
    simp [hval, Box.gamma, Box.active]
  rcases hk with rfl | rfl
  · exact h₁
  · rw [Tail.gamma_neg he, h₁]

theorem Rates.V_residual (r : Rates n G H) (hn : 3 ≤ n) (he : Even n) (f : Fin n → ℝ) :
    Box.V f ≤ G * (mean (fun i => f i ^ 2) - 2 * ‖first f‖ ^ 2) / 2 := by
  rw [← residual_sum hn, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm (Box.V _),
    Tail.V_fourier, mul_sum]
  refine sum_le_sum fun k _ => ?_
  by_cases hk : k = 1 ∨ k = -1
  · simp [residual, hk, gamma_first_zero hn he k hk]
  rw [residual, ite_eq_right hk]
  exact mul_le_mul_of_nonneg_right (r.coeff _ k.val_lt) (sq_nonneg _)

theorem Rates.T_residual (r : Rates n G H) (hn : 3 ≤ n) (he : Even n)
    (f : Fin n → ℝ) (i : Fin n) :
    Box.T f i ^ 2 ≤ H ^ 2 * (mean (fun j => f j ^ 2) - 2 * ‖first f‖ ^ 2) := by
  have hin := inversion (realList (grid (Box.T f))) (ZMod.finEquiv n i)
  rw [realList, Tail.grid_apply] at hin
  have hb : |Box.T f i| ≤ ∑ k : ZMod n, Box.gamma n k.val * residual f k := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hin]
    refine (norm_sum_le _ _).trans_eq ?_
    refine sum_congr rfl fun k _ => ?_
    rw [norm_mul, norm_w, mul_one, Tail.norm_hat_T he]
    by_cases hk : k = 1 ∨ k = -1
    · rw [gamma_first_zero hn he k hk, zero_mul, zero_mul]
    rw [residual, ite_eq_right hk]
  rw [← residual_sum hn, ← sq_abs (Box.T f i)]
  exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans
    ((sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_right r.squares (sum_nonneg fun _ _ => sq_nonneg _)))

theorem Rates.T_second (r : Rates n G H) (he : Even n) (f : Fin n → ℝ) :
    mean (fun i => Box.T f i ^ 2) ≤ G * (2 * Box.V f) := by
  rw [Tail.mean_sq, Tail.V_fourier, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [Tail.norm_hat_T he, mul_pow, ← mul_assoc, sq (Box.gamma n k.val)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (r.coeff _ k.val_lt) (Box.gamma_nonneg _ _)) (sq_nonneg _)

theorem potential_mean (s : Fin n → Bool) :
    Box.amplitude n * mean (Sample.potential s) = 2 * Box.score s := by
  rw [Box.score, ← Tail.mean_self_T, ← Tail.mean_mul]
  congr 1
  funext i
  unfold Sample.potential Box.field
  cases s i <;> simp

omit [NeZero n] in
theorem potential_second (s : Fin n → Bool) :
    mean (fun i => Sample.potential s i ^ 2) =
      mean (fun i => Box.T (Box.field s) i ^ 2) := by
  congr 1
  funext i
  unfold Sample.potential
  cases s i <;> simp

theorem Rates.variance (r : Rates n G H) (he : Even n) (s : Fin n → Bool) :
    mean (fun i => Sample.potential s i ^ 2) - mean (Sample.potential s) ^ 2 ≤
      (G * Box.amplitude n / 2) ^ 2 := by
  have h := r.T_second he (Box.field s)
  rw [← potential_second, ← Box.score, ← potential_mean] at h
  linarith only [h, sq_nonneg (mean (Sample.potential s) - G * Box.amplitude n / 2)]

theorem coarse {P : ℝ} (hn : 6 ≤ n) (he : Even n) (rates : Rates n G H)
    (_hg : 0 ≤ G) (s : Fin n → Bool) (hp : P ^ 2 = 2 * ‖first (Box.field s)‖ ^ 2) :
    P ^ 2 ≤ Box.amplitude n ^ 2 ∧
    Box.score s ≤ G * (Box.amplitude n ^ 2 - P ^ 2) / 2 ∧
    (∀ i, Box.T (Box.field s) i ^ 2 ≤ H ^ 2 * (Box.amplitude n ^ 2 - P ^ 2)) ∧
    mean (fun i => Sample.potential s i ^ 2) - mean (Sample.potential s) ^ 2 ≤
      (G * Box.amplitude n / 2) ^ 2 := by
  have hn' : 3 ≤ n := by omega
  rw [hp, ← Tail.mean_field_sq s]
  refine ⟨?_, rates.V_residual hn' he _, rates.T_residual hn' he _, rates.variance he s⟩
  rw [← sub_nonneg, ← residual_sum hn']
  exact sum_nonneg fun _ _ => sq_nonneg _

end Erdos1045.Filters
