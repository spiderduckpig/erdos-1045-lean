module

public import Diameter.Defs
public import Diameter.SecantJointData
import Diameter.BuildAfterStationaryReduction

/-!
# Chord bounds for the completed center field

Orthogonality bounds the transverse correction before forming any
specific sign pattern. The shorter path in the half-period polygon
then bounds every chord of the reference displacement.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant.Joint

open Finset Real
open scoped ComplexConjugate Fin.NatCast

variable {m : ℕ} [NeZero m]

def base (s : Fin (2*m) → Bool) := centered (centerStep (forced s))

private theorem re_sq (v : ℂ) : 2 * v.re ^ 2 = (v ^ 2).re + ‖v‖ ^ 2 := by
  rw [sq v, Complex.mul_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private theorem coefficient (hm : 1 < m) (s : Fin (2*m) → Bool) :
    2 * ‖Secant.coeff (forced s)‖ ^ 2 ≤ (amp m)^2 := by
  let f := forced s
  let g := Secant.coeff f
  have h₁ : (∑ i, f i ^ 2) = (m : ℝ) * amp m ^ 2 := by
    have h (i : Fin m) : f i ^ 2 = amp m ^ 2 := by
      change (amp m * sign s i) ^ 2 = _
      rw [mul_pow, sign_sq, mul_one]
    simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h₂ : (∑ i, f i * (g * mid i).re) = (m : ℝ) * ‖g‖ ^ 2 := by
    have he (i : Fin m) : f i * (g * mid i).re = (g * ((f i : ℂ) * mid i)).re := by
      rw [mul_left_comm]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [he, ← Complex.re_sum, ← mul_sum, ← coeff_conj]
    change (g * (conj g * m)).re = _
    rw [← mul_assoc, Complex.mul_conj', Complex.mul_re]
    simp [sq, Complex.mul_re, mul_comm]
  have h₃ : 2 * (∑ i : Fin m, (g * mid i).re ^ 2) = (m : ℝ) * ‖g‖ ^ 2 := by
    rw [mul_sum]
    simp_rw [re_sq, mul_pow, norm_mul, norm_mid, mul_one, sum_add_distrib, ← Complex.re_sum,
      ← mul_sum, sum_mid_sq hm, mul_zero, Complex.zero_re, zero_add, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have h : 0 ≤ ∑ i, (f i - 2 * (g * mid i).re) ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  have he (i : Fin m) : (f i - 2 * (g * mid i).re)^2 =
      f i ^ 2 - 4 * (f i * (g * mid i).re) + 4 * (g * mid i).re ^ 2 := by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, h₁, h₂] at h
  change 2 * ‖g‖ ^ 2 ≤ _
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < m by positivity)
  linarith only [h,h₃]

theorem base_step (hm : 1 < m) (ha : 3 * (amp m)^2 ≤ (2.73:ℝ)^2)
    (s : Fin (2*m) → Bool) (i : Fin m) :
    ‖base s (i+1) - base s i‖ ≤ epsilon m * 2.73 := by
  have h := coefficient hm s
  have h₁ := Complex.abs_im_le_norm (Secant.coeff (forced s) * mid i)
  rw [norm_mul, norm_mid, mul_one] at h₁
  have h₂ := sq_le_sq.mpr (h₁.trans (le_abs_self _))
  have h₃ : forced s i ^ 2 = amp m ^ 2 := by
    change (amp m * sign s i) ^ 2 = _
    rw [mul_pow, sign_sq, mul_one]
  rw [base, centered_step (sum_centerStep hm _), centerStep, norm_mul, norm_mul,
    norm_mid, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (epsilon_pos m)]
  apply mul_le_mul_of_nonneg_left _ (epsilon_pos m).le
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2.73)).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero,
    sub_zero, add_zero, zero_add, mul_one, freePart]
  rw [Complex.mul_im] at h₂
  linarith only [h,h₂,h₃,ha]

private theorem cast_add (a b : ℕ) : ((a+b : ℕ) : Fin m) = (a : Fin m) + (b : Fin m) := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_natCast, Fin.val_natCast, Fin.val_natCast, Nat.add_mod]

private theorem cast_mod : (m : Fin m) = 0 := by
  apply Fin.ext
  rw [Fin.val_natCast, Nat.mod_self, Fin.val_zero]

private theorem walk {f : Fin m → ℂ} {C : ℝ} (hf : ∀ i, ‖f (i+1) - f i‖ ≤ C)
    (a : Fin m) (k : ℕ) : ‖f (a + (k : Fin m)) - f a‖ ≤ k * C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cast_add, show ((1:ℕ) : Fin m) = 1 from rfl, ← add_assoc,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ C]
    rw [← dist_eq_norm]
    apply (dist_triangle _ (f (a + (k : Fin m))) _).trans
    rw [dist_eq_norm, dist_eq_norm]
    exact add_le_add (hf _) ih

private theorem cyclic {f : Fin m → ℂ} {C : ℝ} (hf : ∀ i, ‖f (i+1) - f i‖ ≤ C)
    (a : Fin m) (k : ℕ) (hk : k ≤ m) :
    ‖f (a + (k : Fin m)) - f a‖ ≤ (min k (m-k) : ℕ) * C := by
  by_cases h : k ≤ m-k
  · rw [min_eq_left h]; exact walk hf a k
  rw [min_eq_right (le_of_not_ge h), norm_sub_rev]
  have he := walk hf (a + (k : Fin m)) (m-k)
  rwa [add_assoc, ← cast_add, Nat.add_sub_of_le hk, cast_mod, add_zero] at he

private theorem index_cast (i : Fin (2*m)) : halfIndex i = (i.val : Fin m) := by
  apply Fin.ext
  exact (Fin.val_natCast _ _).symm

theorem arc {f : Fin m → ℂ} {C : ℝ} (hf : ∀ i, ‖f (i+1) - f i‖ ≤ C)
    (i j : Fin (2*m)) (hij : j < i) :
    let k := Word.layer i j
    ‖shift f i - shift f j‖ ≤ (min k (m-k) : ℕ) * C := by
  let k := Word.layer i j
  have hk : k ≤ m := by have := (Word.layer_bounds hij).2; unfold k; omega
  change ‖f (halfIndex i) - f (halfIndex j)‖ ≤ _
  rw [index_cast, index_cast]
  by_cases h : i.val - j.val ≤ 2*m - (i.val - j.val)
  · have he : j.val + k = i.val := by unfold k Word.layer; omega
    have hb := cyclic hf (j.val : Fin m) k hk
    rwa [← cast_add, he] at hb
  · have he : i.val + k = j.val + (m + m) := by unfold k Word.layer; omega
    have hb := cyclic hf (i.val : Fin m) k hk
    rw [← cast_add, he, cast_add, cast_add, cast_mod, add_zero, add_zero] at hb
    rw [norm_sub_rev]
    exact hb

theorem norm_layer (i j : Fin (2*m)) (hij : j < i) :
    ‖grid i - grid j‖ = 2 * sin (π * Word.layer i j / ((2*m : ℕ):ℝ)) := by
  rw [grid_norm_sub hij, Spectral.sine, Word.layer]
  by_cases h : i.val - j.val ≤ 2*m - (i.val - j.val)
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_not_ge h), Nat.cast_sub (by omega : i.val-j.val ≤ 2*m)]
    have hn : ((2*m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by decide) (NeZero.ne m))
    rw [show π * (((2*m : ℕ):ℝ) - ((i.val-j.val:ℕ):ℝ)) / ((2*m : ℕ):ℝ) =
        π - π * ((i.val-j.val:ℕ):ℝ) / ((2*m : ℕ):ℝ) by field_simp, sin_pi_sub]

theorem bound (hm : 1 < m) (ha : 3 * (amp m)^2 ≤ (2.73:ℝ)^2)
    (s : Fin (2*m) → Bool) (i j : Fin (2*m)) (hij : j < i) {x : ℝ}
    (hs : let k := Word.layer i j
          let n := ((2*m:ℕ):ℝ)
          2.73 / n * (min k (m-k):ℕ) * sin (π/n) ≤ x * sin (π*k/n)) :
    ‖ratio (shift (base s)) i j‖ ≤ x := by
  rw [ratio, norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (grid_injective.ne hij.ne'))),
    norm_layer i j hij]
  apply (arc (base_step hm ha s) i j hij).trans
  dsimp only at hs ⊢
  unfold epsilon step
  push_cast at hs ⊢
  convert mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 2 by norm_num) using 1 <;> ring

end Erdos1045.Secant.Joint
