module

public import Diameter.FourierCov

/-!
# Chord layer energies as half-grid covariance sums
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral

open Finset Perimeter OddCase
open scoped ComplexConjugate Fin.CommRing

variable {n k h : ℕ} [NeZero n]

theorem real_parseval (f : ZMod n → ℝ) :
    (n : ℝ)/2 * (∑ i, (f i)^2) =
      (n : ℝ)^2 / 2 * ‖hat (fun i ↦ (f i : ℂ)) 0‖^2 +
        ∑ h ∈ layers n, (n : ℝ)^2 * weight n h * ‖hat (fun i ↦ (f i : ℂ)) (h : ZMod n)‖^2 := by
  have hs := parseval (fun i ↦ (f i : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hs
  rw [hs, sum_cyclic_layers (fun l ↦ ‖hat (fun i ↦ (f i : ℂ)) l‖^2)
    (fun i ↦ by rw [hat_real_neg, RCLike.norm_conj])]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

theorem hat_const_zero (c : ℂ) {l : ZMod n} (hl : l ≠ 0) : hat (fun _ ↦ c) l = 0 := by
  rw [hat_apply, ← sum_mul]
  simp only [← mul_neg, sum_w_mul, ite_eq_right (neg_ne_zero.mpr hl), zero_mul, mul_zero]

theorem layer_real_at_zero (z : Fin n → ℂ) (hk : k ∈ layers n) :
    (n : ℝ)^2 / 2 *
      ‖hat (fun i ↦ (((chord (cyclic z) (k : ZMod n) i).re - 1 : ℝ) : ℂ)) 0‖^2 =
        Cone.deficit z ^ 2 / (2 * (n : ℝ)^2) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have he := sum_ratio_cyclic z k (fun v ↦ v.re - 1)
  simp only [sum_sub_distrib, ← Complex.re_sum, Cone.mean_ratio z hk,
    sum_const, card_univ, Fintype.card_fin, ZMod.card, nsmul_eq_mul, mul_one] at he
  have hs : ∑ i, ((chord (cyclic z) (k : ZMod n) i).re - 1) =
      (Word.correlation z).re - n := by
    rw [sum_sub_distrib, ← Complex.re_sum, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
    exact he.symm
  rw [hat_zero, ← Complex.ofReal_sum, hs, norm_mul, norm_inv, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Cone.deficit_eq]
  field_simp
  ring

theorem layer_imag_at_zero {z : Fin n → ℂ} (hg : Word.Gauge z) (hk : k ∈ layers n) :
    imHat (chord (cyclic z) (k : ZMod n)) 0 = 0 := by
  have he := sum_ratio_cyclic z k Complex.im
  rw [← Complex.im_sum, Cone.mean_ratio z hk, hg.2.1] at he
  rw [imHat, hat_zero, ← Complex.ofReal_sum, ← he, Complex.ofReal_zero, mul_zero]

theorem layer_real (hn : 4 ≤ n) (z : Fin n → ℂ) (hk : k ∈ layers n) :
    (n : ℝ)/2 * Cone.realPart z k = Cone.deficit z ^ 2 / (2 * (n : ℝ)^2) +
      ∑ h ∈ layers n, cov z h (layerA n h k) (layerB n h k) := by
  rw [Cone.realPart, sum_ratio_cyclic z k (fun v ↦ (v.re - 1)^2), real_parseval,
    layer_real_at_zero z hk]
  congr 1
  refine sum_congr rfl fun h hh ↦ ?_
  obtain ⟨hk₀,hk₁⟩ := mem_layers.mp hk
  obtain ⟨hh₀,hh₁⟩ := mem_layers.mp hh
  have hv := ZMod.val_natCast_of_lt (by omega : h < n)
  have hs := layer_covariance (cyclic z) hk₀ (by omega) (l := (h : ZMod n))
    (by rw [hv]; omega) (by rw [hv]; omega)
  rw [hv] at hs
  simp only [Complex.ofReal_sub, Complex.ofReal_one, hat_sub,
    hat_const_zero 1 (cast_ne_zero_of_pos_lt hh₀ (by omega : h < n)), sub_zero]
  exact congrArg (fun x ↦ (n : ℝ)^2 * weight n h * x) hs.1

theorem layer_imag (hn : 4 ≤ n) {z : Fin n → ℂ} (hg : Word.Gauge z) (hk : k ∈ layers n) :
    (n : ℝ)/2 * Cone.imagPart z k =
      ∑ h ∈ layers n, cov z h (layerB n h k) (layerA n h k) := by
  rw [Cone.imagPart, sum_ratio_cyclic z k (fun v ↦ v.im^2), real_parseval]
  change (n : ℝ)^2 / 2 * ‖imHat (chord (cyclic z) (k : ZMod n)) 0‖^2 + _ = _
  rw [layer_imag_at_zero hg hk, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
  refine sum_congr rfl fun h hh ↦ ?_
  obtain ⟨hk₀,hk₁⟩ := mem_layers.mp hk
  obtain ⟨hh₀,hh₁⟩ := mem_layers.mp hh
  have hv := ZMod.val_natCast_of_lt (by omega : h < n)
  have hs := layer_covariance (cyclic z) hk₀ (by omega) (l := (h : ZMod n))
    (by rw [hv]; omega) (by rw [hv]; omega)
  rw [hv] at hs
  exact congrArg (fun x ↦ (n : ℝ)^2 * weight n h * x) hs.2

end Erdos1045.Spectral
