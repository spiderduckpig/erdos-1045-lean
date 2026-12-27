module

public import Diameter.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import Diameter.BuildAfterFourierPoly

/-!
# A finite trigonometric sign inequality

The cosine transform of the sampled weight is controlled by varying
the half-angle. Adding an endpoint-vanishing correction gives a
nonpositive derivative on the entire open interval.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Word.Sine

open Finset Real

variable {n k : ℕ}

def waveSum (n : ℕ) (x : ℝ) := ∑ l ∈ range n, sin (2 * (l : ℝ) * x)

theorem waveSum_mul (n : ℕ) (x : ℝ) :
    2 * waveSum n x * sin x = cos x - cos (2 * n * x - x) := by
  induction n with
  | zero => simp [waveSum]
  | succ n ih =>
    rw [waveSum, sum_range_succ, mul_add, add_mul, ← waveSum, ih,
      Nat.cast_succ, show 2 * ((n : ℝ) + 1) * x - x = 2 * n * x + x by ring,
      cos_add, cos_sub]
    ring

theorem waveSum_eq {x : ℝ} (hx : sin x ≠ 0) (n : ℕ) :
    2 * waveSum n x =
      (1 - cos (2 * n * x)) * (cos x / sin x) - sin (2 * n * x) := by
  apply mul_right_cancel₀ hx
  rw [waveSum_mul, cos_sub, sub_mul, mul_assoc _ (cos x / sin x), div_mul_cancel₀ _ hx]
  ring

theorem derivative_sign (hn : 2 ≤ n) (hk : 0 < k) (hk' : k < n)
    {t : ℝ} (ht : 0 < t) (ht' : t < π / n) :
    waveSum n (t + k * (π / n)) + waveSum n (t - k * (π / n)) +
        sin (2 * n * t) ≤ 0 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₂ : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk'
  have hnp : 0 < (n : ℝ) := by linarith
  have hp : 0 < π / n := by positivity
  have ha : π / n ≤ k * (π / n) := le_mul_of_one_le_left hp.le hk₁
  have hb : k * (π / n) + π / n ≤ π := by
    simpa only [add_mul, one_mul, mul_div_cancel₀ _ hnp.ne'] using
      (mul_le_mul_of_nonneg_right hk₂ hp.le)
  have hc : 2 * (π / n) ≤ π := by linarith
  have h₁ := sin_pos_of_pos_of_lt_pi (by linarith : 0 < t + k * (π / n)) (by linarith)
  have h₂ := sin_neg_of_neg_of_neg_pi_lt (by linarith : t - k * (π / n) < 0) (by linarith)
  have h₃ := sin_pos_of_pos_of_lt_pi (by linarith : 0 < 2 * t) (by linarith)
  have hd : cos (t + k * (π / n)) / sin (t + k * (π / n)) +
      cos (t - k * (π / n)) / sin (t - k * (π / n)) ≤ 0 := by
    rw [div_add_div _ _ h₁.ne' h₂.ne]
    refine div_nonpos_of_nonneg_of_nonpos ?_ (mul_neg_of_pos_of_neg h₁ h₂).le
    have he := sin_add (t + k * (π / n)) (t - k * (π / n))
    rw [show t + k * (π / n) + (t - k * (π / n)) = 2 * t by ring] at he
    linarith only [he, h₃]
  have hm := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (cos_le_one (2 * n * t))) hd
  have h₄ := waveSum_eq h₁.ne' n
  have h₅ := waveSum_eq h₂.ne n
  rw [show 2 * n * (t + k * (π / n)) = 2 * n * t + k * (2 * π) by field_simp,
    cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi] at h₄
  rw [show 2 * n * (t - k * (π / n)) = 2 * n * t - k * (2 * π) by field_simp,
    cos_sub_nat_mul_two_pi, sin_sub_nat_mul_two_pi] at h₅
  linarith only [h₄, h₅, hm]

def piece (l : ℕ) (a t : ℝ) : ℝ :=
  sin ((l : ℝ) * t) ^ 2 * cos (2 * l * a) / l

def corrected (n : ℕ) (a t : ℝ) : ℝ :=
  (∑ l ∈ range n, piece l a t) + sin ((n : ℝ) * t) ^ 2 / (2 * n)

theorem piece_deriv (l : ℕ) (a t : ℝ) :
    HasDerivAt (piece l a)
      ((sin (2 * l * (t + a)) + sin (2 * l * (t - a))) / 2) t := by
  by_cases hl : l = 0
  · subst l
    unfold piece
    simpa using (hasDerivAt_const t (0 : ℝ))
  have h : (l : ℝ) ≠ 0 := by exact_mod_cast hl
  have hd := (((((hasDerivAt_id' t).const_mul (l : ℝ)).sin).pow 2).mul_const
    (cos (2 * l * a))).div_const (l : ℝ)
  convert hd using 1
  · rfl
  rw [mul_add, mul_sub, sin_add, sin_sub, mul_assoc 2, sin_two_mul]
  norm_num
  field_simp

theorem corrected_deriv (hn : 0 < n) (a t : ℝ) :
    HasDerivAt (corrected n a)
      ((waveSum n (t + a) + waveSum n (t - a) + sin (2 * n * t)) / 2) t := by
  have hd := HasDerivAt.fun_sum (u := range n) (fun l _ => piece_deriv l a t)
  have hq := ((((hasDerivAt_id' t).const_mul (n : ℝ)).sin).pow 2).div_const (2 * n)
  convert hd.add hq using 1
  · rfl
  have he : (∑ i ∈ range n, (sin (2 * i * (t + a)) + sin (2 * i * (t - a))) / 2) =
      (waveSum n (t + a) + waveSum n (t - a)) / 2 := by
    simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, waveSum]
  rw [he, mul_assoc 2 (n : ℝ) t, sin_two_mul]
  norm_num
  field_simp

theorem transform_nonpos (hn : 2 ≤ n) (hk : 0 < k) (hk' : k < n) :
    (∑ l ∈ range n, sin ((l : ℝ) * (π / n)) ^ 2 *
      cos (2 * l * (k * (π / n))) / l) ≤ 0 := by
  let a := k * (π / n)
  have hd := corrected_deriv (by omega : 0 < n) a
  have hp : 0 ≤ π / n := by positivity
  have hm : AntitoneOn (corrected n a) (Set.Icc 0 (π / n)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hd t).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (derivative_sign hn hk hk' ht.1 ht.2) (by norm_num)
  have he := hm (Set.left_mem_Icc.mpr hp) (Set.right_mem_Icc.mpr hp) hp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simpa [corrected, piece, a, mul_div_cancel₀ _ hn'] using he

end Erdos1045.Word.Sine
