module

public import Diameter.ProjectionConeJ
import Diameter.BuildGroup0248

/-!
# Lower bounds on the mixed multiplier

For low modes the linear sine bound suffices. In the remaining modes we
use the parabola bounding the squared sine on a half circle.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection

open Real Spectral

variable {n h : ℕ}

theorem sine_one_scaled (hn : 128 ≤ n) : 3.14 ≤ n * sine n 1 := by
  have hn' : (128:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have h₀ : 0 ≤ π / n := by positivity
  have h₁ : π/n ≤ (0.025:ℝ) := (div_le_iff₀ hp).mpr (by linarith only [pi_lt_d4, hn'])
  have h₂ : 0.9998 * (π/n) ≤ sin (π/n) := by
    linarith only [sin_ge_sub_cube h₀, h₀,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ h₁ 2) h₀]
  rw [sine, Nat.cast_one, mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ hp.le)
  rw [mul_left_comm, mul_div_cancel₀ _ hp.ne']
  linarith only [pi_gt_d4]

theorem sine_product_le (hl : 1 ≤ h) (hu : h ≤ n/2) :
    (n:ℝ) ^ 2 * (sine n (h+1) * sine n (h-1)) ≤ 4 * (h:ℝ) * (n - (h:ℝ)) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh : 2*(h:ℝ) ≤ n := by exact_mod_cast (show 2*h ≤ n by omega)
  have hp : 0 ≤ (h:ℝ) := Nat.cast_nonneg _
  let x := π * h / n
  let a := π / n
  have ht : sine n (h+1) * sine n (h-1) ≤ sin x ^ 2 := by
    rw [sine,sine,Nat.cast_add,Nat.cast_one,Nat.cast_sub hl,Nat.cast_one,
      show π * ((h:ℝ)+1) / n = x+a by unfold x a; ring,
      show π * ((h:ℝ)-1) / n = x-a by unfold x a; ring, sin_add, sin_sub]
    have h₁ : cos a ^ 2 ≤ 1 := by linarith only [sin_sq_add_cos_sq a,sq_nonneg (sin a)]
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (sin x)),
      sq_nonneg (cos x * sin a)]
  have hcos : (n:ℝ)-2*h ≤ n * cos x := by
    have hc := le_sin_mul (show 0 ≤ ((n:ℝ)-2*h)/n by
      exact div_nonneg (sub_nonneg.mpr hh) hn.le)
      ((div_le_one hn).mpr (by linarith))
    rw [show π/2 * (((n:ℝ)-2*h)/n) = π/2-x by unfold x; field_simp,
      sin_pi_div_two_sub, div_le_iff₀ hn, mul_comm (cos x)] at hc
    exact hc
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg (n:ℝ))).trans ?_
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hh) hcos 2,
    congrArg (fun t => (n:ℝ)^2*t) (sin_sq_add_cos_sq x)]

theorem large_mode_numeric {r t : ℝ} (hr : 14 ≤ r) (ht : 64 ≤ t) :
    0.91 * r * t ≤ (r-1)*(t-1) ∧ r+t ≤ 0.1 * ((r-1)*(t-1)) := by
  have h := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr ht)
  constructor <;> linarith

theorem cone_g_large (hn : 128 ≤ n) (hl : 14 ≤ h) (hu : h ≤ n/2) :
    2 / (n:ℝ) ≤ 0.9 * g n h := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh : (14:ℝ) ≤ h := by exact_mod_cast hl
  have hk : 64 ≤ (n:ℝ)-h := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 64+h ≤ n by omega)
  have h₁ : (0:ℝ) < h-1 := by linarith
  have h₂ : (0:ℝ) < n-h-1 := by linarith
  have hs := sine_pos (by decide : 0 < 1) (by omega : 1 < n)
  have hp := sine_pos (by omega : 0 < h+1) (by omega : h+1 < n)
  have hq := sine_pos (by omega : 0 < h-1) (by omega : h-1 < n)
  rw [g, ite_eq_left ⟨by omega, by omega⟩, u,u]
  field_simp
  have h₃ := (large_mode_numeric hh hk).1
  have h₄ := pow_le_pow_left₀ (by norm_num) (sine_one_scaled hn) 2
  have h₅ := mul_le_mul h₃ h₄ (sq_nonneg _) (mul_pos h₁ h₂).le
  apply le_of_mul_le_mul_left _ (pow_pos hn' 2)
  linarith only [h₅, sine_product_le (by omega : 1 ≤ h) hu,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (show 0 ≤ (n:ℝ)-h by linarith)]

theorem cone_g_small (hl : 2 ≤ h) (hu : h + 2 ≤ n) {r : ℝ}
    (hr : 2 * ((h:ℝ)+1) ≤ r * ((n:ℝ)-h-1)) :
    2 / (n:ℝ) ≤ r * g n h := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp := u_pos (by omega : 0 < h+1) (by omega : h+1 < n)
  have hq := u_pos (by omega : 0 < h-1) (by omega : h-1 < n)
  have he : u n 1 = 1 := div_self (sine_pos (by decide) (by omega : 1 < n)).ne'
  have h₁ := u_slope (by decide : 0 < 1) (by omega : 1 ≤ h+1) (by omega : h+1 < n)
  have h₂ := u_slope (by decide : 0 < 1) (by omega : 1 ≤ h-1) (by omega : h-1 < n)
  rw [Nat.cast_one,one_mul, he, mul_one, Nat.cast_add,Nat.cast_one] at h₁
  rw [Nat.cast_one,one_mul, he, mul_one, Nat.cast_sub (by omega),Nat.cast_one] at h₂
  rw [g, ite_eq_left ⟨hl,hu⟩]
  field_simp
  linarith only [mul_le_mul h₁ h₂ hq.le (hp.le.trans h₁),
    mul_le_mul_of_nonneg_right hr (hq.le.trans h₂)]

end Erdos1045.Projection
