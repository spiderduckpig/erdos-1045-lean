module

public import Diameter.Fourier
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
import Diameter.BuildAfterSaturationStress

/-!
# A bound on the reflected Fourier mode

The second Fourier coefficient of the squared radius is bounded by
the unused squared radius. Removing the two first harmonics in this
coefficient leaves just two mixed terms involving the third harmonics.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Spectral
open scoped ComplexConjugate

/-- Scalar consequence of the second-harmonic bound. -/
theorem reflected_scalar {a b c d : ℝ} (hb : 0 ≤ b) (hab : b ≤ a)
    (hs : a^2 + b^2 + c^2 + d^2 ≤ 1)
    (h : a * b ≤ 1 - a^2 - b^2 + a * c + b * d) :
    b^2 ≤ 0.81 * (1 - a^2) := by
  by_contra! ht
  have h₀ : a^2 + b^2 ≤ 1 := by nlinarith only [hs, sq_nonneg c, sq_nonneg d]
  have h₁ : b^2 ≤ a^2 := (sq_le_sq₀ hb (hb.trans hab)).mpr hab
  have hb' : b ≤ 0.71 := le_of_sq_le_sq (by linarith) (by norm_num)
  have ha' : 0.66 ≤ a := le_of_sq_le_sq (by linarith) (hb.trans hab)
  have hu : 1 - a^2 - b^2 < 0.235 * b^2 := by linarith
  have hx : a * c + b * d ≤ 0.485 * b := by
    apply le_of_sq_le_sq _ (by positivity)
    have he := mul_le_mul_of_nonneg_right h₀ (add_nonneg (sq_nonneg c) (sq_nonneg d))
    nlinarith only [he, hs, hu, sq_nonneg (a * d - b * c), sq_nonneg b]
  linarith only [h, hu, hx, hb, mul_le_mul_of_nonneg_right ha' hb, mul_le_mul_of_nonneg_right hb' hb]

variable {n : ℕ} [NeZero n]

def secondMoment (f : ZMod n → ℂ) : ℂ := ∑ k, f (k + 2) * conj (f k)
def power (f : ZMod n → ℂ) : ℝ := ∑ k, ‖f k‖ ^ 2

theorem secondMoment_le (f : ZMod n → ℂ) : ‖secondMoment f‖ ≤ power f := by
  have hswap : ∑ k, ‖f (k + 2)‖^2 = ∑ k, ‖f k‖^2 :=
    Fintype.sum_equiv (Equiv.addRight 2) _ _ fun _ => rfl
  apply (norm_sum_le univ _).trans
  have h (k : ZMod n) : ‖f (k + 2) * conj (f k)‖ ≤ (‖f (k + 2)‖ ^ 2 + ‖f k‖ ^ 2) * (1/2) := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖f (k + 2)‖ - ‖f k‖)]
  refine (sum_le_sum (s := univ) fun k _ => h k).trans ?_
  rw [← sum_mul, sum_add_distrib, hswap]
  unfold power
  linarith

theorem secondMoment_hat (f : ZMod n → ℂ) :
    (n : ℂ) * secondMoment (hat f) =
    ∑ i, w (i * (-2)) * (‖f i‖ ^ 2 : ℂ) := by
  have ht (k : ZMod n) : hat (fun i => w (i * (-2)) * f i) k = hat f (k + 2) := by
    simp only [hat_apply, ← mul_assoc, ← w_add]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show -(i * k) + i * (-2) = -(i * (k + 2)) by ring]
  have h := sum_mul_eq_sum_hat (fun i => w (i * (-2)) * f i) (fun i => conj (f i))
  simpa only [secondMoment, ht, hat_conj, neg_neg, mul_assoc, Complex.mul_conj'] using h.symm

theorem moment_slack (hn : 2 < n) {f : ZMod n → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖secondMoment (hat f)‖ ≤ 1 - power (hat f) := by
  have h2 : (2 : ZMod n) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod n) ≠ 0 := by
      intro he
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt hn, ZMod.val_zero] at hv
      omega
    exact_mod_cast h
  have hsum : ∑ i : ZMod n, w (i * (-2)) = 0 :=
    (sum_w_mul _).trans (ite_eq_right (neg_ne_zero.mpr h2))
  have h : (n : ℂ) * secondMoment (hat f) =
      ∑ i, w (i * (-2)) * ((‖f i‖ ^ 2 : ℂ) - 1) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hsum, sub_zero, secondMoment_hat]
  have he (i : ZMod n) : ‖w (i * (-2)) * ((‖f i‖ ^ 2 : ℂ) - 1)‖ = 1 - ‖f i‖ ^ 2 := by
    have hi : ‖f i‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (hf i) 2
    rw [norm_mul, norm_w, one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hi)]
    ring
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by exact_mod_cast NeZero.pos n)
  rw [← Complex.norm_natCast, ← norm_mul, h]
  apply (norm_sum_le _ _).trans
  simp only [he, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    mul_one, Complex.norm_natCast, power]
  rw [parseval f, mul_sub, mul_one]

omit [NeZero n] in
private theorem small_modes (hn : 6 < n) :
    (1 : ZMod n) ≠ -1 ∧ (3 : ZMod n) ≠ 1 ∧ (3 : ZMod n) ≠ -1 ∧ (3 : ZMod n) ≠ -3 := by
  have h (k : ℕ) (hk : 0 < k) (hk' : k < n) : (k : ZMod n) ≠ 0 := by
    intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hk', ZMod.val_zero] at hv
    omega
  have h2 : (2 : ZMod n) ≠ 0 := by exact_mod_cast h 2 (by decide) (by omega)
  have h4 : (4 : ZMod n) ≠ 0 := by exact_mod_cast h 4 (by decide) (by omega)
  have h6 : (6 : ZMod n) ≠ 0 := by exact_mod_cast h 6 (by decide) (by omega)
  refine ⟨fun he => h2 ?_, fun he => h2 ?_, fun he => h4 ?_, fun he => h6 ?_⟩
  · rw [show (2 : ZMod n) = 1 + 1 by ring]
    exact (congrArg (· + 1) he).trans (neg_add_cancel _)
  · rw [show (2 : ZMod n) = 3 - 1 by ring, he, sub_self]
  · rw [show (4 : ZMod n) = 3 + 1 by ring, he, neg_add_cancel]
  · rw [show (6 : ZMod n) = 3 + 3 by ring]
    exact (congrArg (· + 3) he).trans (neg_add_cancel _)

private def dropFirst (f : ZMod n → ℂ) (k : ZMod n) : ℂ :=
  if k = 1 ∨ k = -1 then 0 else f k

private theorem power_drop (hn : 6 < n) (f : ZMod n → ℂ) :
    power f = power (dropFirst f) + ‖f 1‖^2 + ‖f (-1)‖^2 := by
  obtain ⟨h, _⟩ := small_modes hn
  have he (k : ZMod n) : ‖f k‖ ^ 2 = ‖dropFirst f k‖ ^ 2 +
      (if k = 1 then ‖f 1‖ ^ 2 else 0) + (if k = -1 then ‖f (-1)‖ ^ 2 else 0) := by
    by_cases h₁ : k = 1
    · simp [h₁, dropFirst, h]
    by_cases h₂ : k = -1
    · simp [h₂, dropFirst, h.symm]
    simp [dropFirst, h₁, h₂]
  unfold power
  calc
    _ = ∑ k, (‖dropFirst f k‖ ^ 2 + (if k = 1 then ‖f 1‖ ^ 2 else 0) +
        (if k = -1 then ‖f (-1)‖ ^ 2 else 0)) := sum_congr rfl fun k _ => he k
    _ = _ := by simp [sum_add_distrib]

private theorem third_le (hn : 6 < n) (f : ZMod n → ℂ) :
    ‖f 3‖ ^ 2 + ‖f (-3)‖ ^ 2 ≤ power (dropFirst f) := by
  obtain ⟨_, h₁, h₂, h₃⟩ := small_modes hn
  have h₄ : (-3 : ZMod n) ≠ 1 := fun h => h₂ (neg_eq_iff_eq_neg.mp h)
  have h₅ : (-3 : ZMod n) ≠ -1 := fun h => h₁ (neg_injective h)
  have h : ∑ k ∈ ({3,-3} : Finset (ZMod n)), ‖dropFirst f k‖^2 ≤ power (dropFirst f) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  simpa [h₃, dropFirst, h₁, h₂, h₄, h₅] using h

private theorem moment_drop (hn : 6 < n) (f : ZMod n → ℂ) :
    secondMoment f = secondMoment (dropFirst f) + f 1 * conj (f (-1)) +
      f 3 * conj (f 1) + f (-1) * conj (f (-3)) := by
  obtain ⟨h₁, h₂, h₃, _⟩ := small_modes hn
  have h₄ : (-3 : ZMod n) ≠ 1 := fun h => h₃ (neg_eq_iff_eq_neg.mp h)
  have h₅ : (-3 : ZMod n) ≠ -1 := fun h => h₂ (neg_injective h)
  have he (k : ZMod n) : f (k + 2) * conj (f k) =
      dropFirst f (k + 2) * conj (dropFirst f k) +
      (if k = -1 then f 1 * conj (f (-1)) else 0) +
      (if k = 1 then f 3 * conj (f 1) else 0) +
      (if k = -3 then f (-1) * conj (f (-3)) else 0) := by
    by_cases h : k = -1
    · simp [h, dropFirst, show (-1 : ZMod n) + 2 = 1 by ring, h₁.symm, h₅.symm]
    by_cases h' : k = 1
    · simp [h', dropFirst, show (1 : ZMod n) + 2 = 3 by ring, h₁, h₄.symm]
    by_cases h'' : k = -3
    · simp [h'', dropFirst, show (-3 : ZMod n) + 2 = -1 by ring, h₄, h₅]
    have h₆ : k + 2 ≠ 1 := fun he => h (by rw [← add_sub_cancel_right k 2, he]; ring)
    have h₇ : k + 2 ≠ -1 := fun he => h'' (by rw [← add_sub_cancel_right k 2, he]; ring)
    simp [dropFirst, h, h', h'', h₆, h₇]
  calc
    secondMoment f = ∑ k, (dropFirst f (k + 2) * conj (dropFirst f k) +
        (if k = -1 then f 1 * conj (f (-1)) else 0) +
        (if k = 1 then f 3 * conj (f 1) else 0) +
        (if k = -3 then f (-1) * conj (f (-3)) else 0)) := sum_congr rfl fun k _ => he k
    _ = _ := by simp [sum_add_distrib, secondMoment]

/-- The first harmonic of a cyclic list bounded by one controls its reflection. -/
theorem reflected_power (hn : 6 < n) {f : ZMod n → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1)
    (hor : ‖hat f (-1)‖ ≤ ‖hat f 1‖) :
    ‖hat f (-1)‖^2 ≤ 0.81 * (1 - ‖hat f 1‖^2) := by
  let g := hat f
  have h := moment_slack (show 2 < n by omega) hf
  change ‖secondMoment g‖ ≤ 1 - power g at h
  have h₁ := secondMoment_le (dropFirst g)
  have h₂ := power_drop hn g
  have h₃ := third_le hn g
  apply reflected_scalar (c := ‖g 3‖) (d := ‖g (-3)‖) (norm_nonneg _) hor
  · change ‖g 1‖^2 + ‖g (-1)‖^2 + ‖g 3‖^2 + ‖g (-3)‖^2 ≤ 1
    linarith only [h₂, h₃, h, norm_nonneg (secondMoment g)]
  · have he : g 1 * conj (g (-1)) =
        secondMoment g - secondMoment (dropFirst g) - g 3 * conj (g 1) - g (-1) * conj (g (-3)) := by
      rw [moment_drop hn g]
      ring
    have ht : ‖g 1 * conj (g (-1))‖ ≤
        ‖secondMoment g‖ + ‖secondMoment (dropFirst g)‖ +
          ‖g 3 * conj (g 1)‖ + ‖g (-1) * conj (g (-3))‖ := by
      rw [he]
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    simp only [norm_mul, Complex.norm_conj] at ht
    change ‖g 1‖ * ‖g (-1)‖ ≤ 1 - ‖g 1‖^2 - ‖g (-1)‖^2 + ‖g 1‖ * ‖g 3‖ + ‖g (-1)‖ * ‖g (-3)‖
    linarith only [h, h₁, h₂, ht]

end Erdos1045.Cone
