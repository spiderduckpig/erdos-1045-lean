module

public import Diameter.Defs
public import Diameter.FrozenGap
public import Diameter.FrozenRMS

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Finset Real
open Erdos1045.Spectral (hat energy)
open Tail (mean grid realList)

variable {n m : ℕ} [NeZero n] [NeZero m]

def aS (θ : Fin n → ℝ) : ℝ := √(energy (realList (grid θ)))
def aD (θ : Fin n → ℝ) : ℝ := (n : ℝ) / 2 * ∑ i, θ i ^ 2

theorem aS₀ (θ : Fin n → ℝ) : 0 ≤ aS θ := sqrt_nonneg _

omit [NeZero n] in
theorem aD₀ (θ : Fin n → ℝ) : 0 ≤ aD θ := by unfold aD; positivity

theorem aS_sq (θ : Fin n → ℝ) : aS θ ^ 2 = energy (realList (grid θ)) :=
  sq_sqrt (by unfold energy; positivity)

theorem aD_mean (θ : Fin n → ℝ) :
    (n : ℝ) ^ 2 * mean (fun i => θ i ^ 2) = 2 * aD θ := by
  have hn := NeZero.ne (n : ℝ)
  unfold aD mean
  field_simp

theorem mean_hat (θ : Fin n → ℝ) :
    hat (realList (grid θ)) 0 = (mean θ : ℂ) := by
  rw [Erdos1045.Spectral.hat_zero, mean, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, ← Tail.sum_grid θ, Complex.ofReal_sum]
  rfl

theorem list_sq (θ : Fin n → ℝ) :
    (∑ i, ‖realList (grid θ) i‖ ^ 2) = ∑ i, θ i ^ 2 := by
  rw [← Tail.sum_grid (fun i => θ i ^ 2)]
  simp only [realList, Complex.norm_real, Real.norm_eq_abs, sq_abs, grid]

theorem small_mean {θ : Fin n → ℝ} (hz : ∑ i, sin (θ i) = 0) (ht : ∀ i, |θ i| ≤ 0.078) :
    (n : ℝ) * mean θ ^ 2 ≤ 0.000004 * ∑ i, θ i ^ 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (angle_mean hz ht) 2
  have h₂ := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : ℝ)) (fun i => |θ i|)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sq_abs] at h₂
  rw [sq_abs] at h₁
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc, ← pow_two, ← mul_pow, mean, mul_inv_cancel_left₀ hn.ne']
  linarith only [h₁, h₂, sq_nonneg (∑ i, |θ i|)]

variable {θ : Fin (2 * m) → ℝ}

theorem periodic_list (hp : ∀ i, θ (i + Word.half m) = θ i) (i : ZMod (2 * m)) :
    realList (grid θ) (i + m) = realList (grid θ) i := by
  have he : ZMod.finEquiv (2 * m) (Word.half m) = (m : ZMod (2 * m)) := by
    rw [← Tail.finEquiv_cast, Word.val_half]
  rw [← he, realList, grid, map_add, RingEquiv.symm_apply_apply, hp]
  rfl

theorem angle_deficit (hm : 64 ≤ m) (hp : ∀ i, θ (i + Word.half m) = θ i)
    (hz : ∑ i, sin (θ i) = 0) (ht : ∀ i, |θ i| ≤ 0.078) :
    aD θ ≤ 0.509 * aS θ ^ 2 := by
  have hn : (128 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 128 ≤ 2*m by omega)
  have h₁ := angular_gap (periodic_list hp)
  rw [mean_hat, Complex.norm_real, Real.norm_eq_abs, sq_abs, list_sq] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (small_mean hz ht)
    (show 0 ≤ ((2 * m : ℕ) : ℝ) - 2 by linarith only [hn])
  have hs : 0 ≤ ∑ i, θ i ^ 2 := by positivity
  rw [aD, aS_sq]
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hn hs, hs]

theorem scaled_angle (hm : 64 ≤ m) (hp : ∀ i, θ (i + Word.half m) = θ i)
    (hz : ∑ i, sin (θ i) = 0) (ht : ∀ i, |θ i| ≤ 0.078) (i : Fin (2 * m)) :
    ((2 * m : ℕ) : ℝ) * |θ i| ≤ 4.32 * kappa ((2 * m : ℕ) : ℝ) * aS θ := by
  let N := ((2 * m : ℕ) : ℝ)
  have hn : 128 ≤ N := by unfold N; exact_mod_cast (show 128 ≤ 2*m by omega)
  have hn₀ : 0 < N := by linarith
  have ha := aS₀ θ
  have hκ := kappa_one hn
  have h₁ := angle_point (periodic_list hp) (ZMod.finEquiv _ i)
  rw [mean_hat, realList, Tail.grid_apply, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, ← aS_sq] at h₁
  have h₂ : 2 * Secant.harmonic m ≤ (4.3 * kappa N) ^ 2 := by
    simpa only [N, Nat.cast_mul, Nat.cast_ofNat] using harmonic_bound hm
  have h₃ : N * |θ i - mean θ| ≤ 4.3 * kappa N * aS θ := by
    have hk₀ : 0 ≤ kappa N := by linarith only [hκ]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow (4.3 * _)]
    exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))
  have h₄ : N * |mean θ| ≤ 0.02 * aS θ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_abs]
    have hd := angle_deficit hm hp hz ht
    unfold aD at hd
    unfold N at *
    linarith only [mul_le_mul_of_nonneg_left (small_mean hz ht) hn₀.le, hd, sq_nonneg (aS θ)]
  have h₅ : |θ i| ≤ |θ i - mean θ| + |mean θ| := by
    simpa only [sub_add_cancel] using abs_add_le (θ i - mean θ) (mean θ)
  change N * |θ i| ≤ 4.32 * kappa N * aS θ
  linarith only [h₃, h₄, mul_le_mul_of_nonneg_right hκ ha, mul_le_mul_of_nonneg_left h₅ hn₀.le]

end Erdos1045.Frozen
