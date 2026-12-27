module

public import Diameter.Defs
public import Diameter.BoxModel
public import Diameter.FourierBounds
public import Mathlib.Tactic.GCongr
import Diameter.BuildAfterFrozenError

/-!
# Scalar estimates for a trial with prescribed opposite pairs

The radial edge field is reduced by a relative amount `0.03/n²`. This leaves
room for the transverse correction that makes the edge increments sum to zero.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.EvenTrial

open Real Spectral

variable {n : ℕ}

/-- Factor by which the entire center field is contracted. -/
def shrink (x : ℝ) : ℝ := 1 - 0.03 / x ^ 2

theorem shrink_mem {x : ℝ} (hx : 128 ≤ x) : shrink x ∈ Set.Icc (0 : ℝ) 1 := by
  have hx' : 0 < x := by linarith
  unfold shrink
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith)),
    sub_le_self _ (by positivity)⟩

theorem amplitude_bounds (hn : 128 ≤ n) : π / 2 ≤ Box.amplitude n ∧ Box.amplitude n ≤ 1.571 := by
  have hn' : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  let t := π / (2 * (n : ℝ))
  have ht₀ : 0 < t := by unfold t; positivity
  have ht₁ : t ≤ 0.0123 := by
    unfold t
    rw [div_le_iff₀ (by positivity)]
    linarith only [hn', pi_lt_d4]
  have ht : t < π / 2 := by linarith only [ht₁, pi_gt_d2]
  have hid : (n : ℝ) * t = π / 2 := by unfold t; field_simp
  change π / 2 ≤ (n : ℝ) * tan t ∧ (n : ℝ) * tan t ≤ 1.571
  constructor
  · exact hid.ge.trans (mul_le_mul_of_nonneg_left (le_tan ht₀.le ht) hn₀.le)
  · have hc : 0.99992 ≤ cos t := by
      linarith only [pow_le_pow_left₀ ht₀.le ht₁ 2, one_sub_sq_div_two_le_cos (x := t)]
    rw [tan_eq_sin_div_cos, ← mul_div_assoc,
      div_le_iff₀ (by linarith only [hc] : 0 < cos t)]
    linarith only [hid, mul_le_mul_of_nonneg_left (sin_le ht₀.le) hn₀.le, hc, pi_lt_d4]

theorem step_eq (hn : 128 ≤ n) :
    cos (π / n) + (sin (π / n) / n) * Box.amplitude n = 1 := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let t := π / (2 * (n : ℝ))
  have ht : t < π / 2 := by
    have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    unfold t
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hn₁ pi_pos]
  have hc : cos t ≠ 0 := (cos_pos_of_mem_Ioo
    ⟨by have : 0 < t := by unfold t; positivity
        linarith only [this, pi_pos], ht⟩).ne'
  have he : π / n = 2 * t := by unfold t; field_simp
  rw [Box.amplitude, he, cos_two_mul_eq_one_sub, sin_two_mul]
  change 1 - 2 * sin t ^ 2 + 2 * sin t * cos t / (n : ℝ) * (n * tan t) = 1
  rw [tan_eq_sin_div_cos]
  field_simp
  ring

theorem edge_size {p q : ℝ} (hp : |p| ≤ 0.1) (hq : |q| ≤ 1.571) :
    p ^ 2 + q ^ 2 ≤ (1.6 : ℝ) ^ 2 := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg p) hp 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg q) hq 2
  rw [sq_abs] at h₁ h₂
  linarith

/-- At offset one from an opposite vertex we keep the radial and transverse terms
separate. Using a single triangle inequality here would lose the needed slack. -/
theorem neighboring (hn : 128 ≤ n) {p q : ℝ} (hp : |p| ≤ 0.1) (hq : |q| ≤ Box.amplitude n) :
    (cos (π / n) + shrink n * (sin (π / n) / n) * q) ^ 2 +
      (shrink n * (sin (π / n) / n) * p) ^ 2 ≤ 1 := by
  have hn' : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  let d := sin (π / n) / n
  have hd : 0 ≤ d := by
    have hs : 0 < sin (π / n) := by
      simpa only [sine, Nat.cast_one, mul_one] using sine_pos (by decide : 0 < 1)
        (show 1 < n by omega)
    exact div_nonneg hs.le hn₀.le
  have hd' : d ≤ 4 / (n : ℝ) ^ 2 := by
    calc
      d ≤ (π / n) / n := div_le_div_of_nonneg_right (sin_le (by positivity)) hn₀.le
      _ = π / (n : ℝ) ^ 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith [pi_lt_d2]) (sq_nonneg _)
  have hA : 1.5 ≤ Box.amplitude n := by linarith only [(amplitude_bounds hn).1, pi_gt_d2]
  have hc : 0 ≤ cos (π / n) := by
    apply cos_nonneg_of_mem_Icc
    constructor
    · exact (by linarith only [pi_pos] : -(π / 2) ≤ 0).trans (by positivity)
    · exact div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith)
  have ht := shrink_mem hn'
  have htd := mul_nonneg ht.1 hd
  let r := cos (π / n) + shrink n * d * Box.amplitude n
  have hr : 0 ≤ r := add_nonneg hc (mul_nonneg htd (by linarith))
  have hgap : r + d ^ 2 * 0.01 ≤ 1 := by
    have h₁ : 0.01 * d ≤ 0.03 / (n : ℝ) ^ 2 * Box.amplitude n := by
      have h₂ := mul_le_mul_of_nonneg_left hA
        (show (0 : ℝ) ≤ 0.03 / (n : ℝ) ^ 2 by positivity)
      simp only [div_eq_mul_inv] at h₂ hd' ⊢
      linarith only [h₂, hd', hd]
    have he : cos (π / n) + d * Box.amplitude n = 1 := step_eq hn
    unfold r shrink
    linarith only [he, mul_le_mul_of_nonneg_left h₁ hd]
  have hr' : |cos (π / n) + shrink n * d * q| ≤ r := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hc, abs_mul, abs_of_nonneg htd]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hq htd)
  have ht' : |shrink n * d * p| ≤ d * 0.1 := by
    rw [abs_mul, abs_of_nonneg htd]
    exact mul_le_mul (mul_le_of_le_one_left hd ht.2) hp (abs_nonneg _) hd
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hr' 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) ht' 2
  rw [sq_abs] at h₁ h₂
  have hr1 : r ≤ 1 := by nlinarith only [hgap, sq_nonneg d]
  change (cos (π / n) + shrink n * d * q) ^ 2 + (shrink n * d * p) ^ 2 ≤ 1
  nlinarith only [hgap, h₁, h₂, mul_le_of_le_one_right hr hr1]

theorem quarter_sine {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ π / 4) :
    0.89 * x ≤ sin x := by
  have h₂ : x ^ 2 ≤ 10 / 16 := by
    nlinarith only [pow_le_pow_left₀ h₀ h₁ 2, pi_sq_le_ten]
  exact le_trans (by nlinarith only [h₀, mul_le_mul_of_nonneg_left h₂ h₀]) (sin_ge_sub_cube h₀)

/-- For other near-opposite pairs the ordinary triangle inequality suffices. -/
theorem far_slack {x N : ℝ} (hN : 0 < N) (h₀ : 2 * π / N ≤ x) (h₁ : x ≤ π / 2) :
    cos x + 1.6 * x / N ≤ 1 := by
  have hx : 0 ≤ x := le_trans (by positivity) h₀
  have hs := quarter_sine (x := x/2) (by linarith) (by linarith)
  have hh : 6 / N ≤ x := (div_le_div_of_nonneg_right
    (by linarith only [pi_gt_d2] : 6 ≤ 2 * π) hN.le).trans h₀
  have hc : cos x = 1 - 2 * sin (x / 2) ^ 2 := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using cos_two_mul_eq_one_sub (x/2)
  rw [div_eq_mul_inv] at hh ⊢
  nlinarith only [hc, pow_le_pow_left₀ (by positivity) hs 2, mul_le_mul_of_nonneg_right hh hx,
    sq_nonneg x]

/-- The combined price of the contraction and of the paired logarithm remainder. -/
theorem trial_price {N B E μ : ℝ} (hN : 128 ≤ N) (hB : B ≤ 0.52)
    (hE : E ≤ 0.52)
    (hμ : shrink N ^ 2 * B - 0.51 * (1.8 / N) ^ 2 * E ≤ μ) :
    B - 0.9 / N ^ 2 ≤ μ := by
  have hN' : 0 < N := by linarith
  have ht := shrink_mem hN
  have h₁ := mul_le_mul_of_nonneg_left hB
    (show 0 ≤ 1 - shrink N ^ 2 by nlinarith only [ht.1, ht.2])
  have h₂ := mul_le_mul_of_nonneg_left hE
    (show 0 ≤ 0.51 * (1.8 / N) ^ 2 by positivity)
  have h₃ : 1 - shrink N ^ 2 ≤ 0.06 / N ^ 2 := by
    unfold shrink
    simp only [div_eq_mul_inv]
    nlinarith only [sq_nonneg (0.03 * (N ^ 2)⁻¹)]
  have he : (1.8 / N) ^ 2 = 3.24 / N ^ 2 := by ring
  rw [he] at h₂ hμ
  simp only [div_eq_mul_inv] at h₂ h₃ hμ ⊢
  linarith only [h₁, h₂, h₃, hμ, show 0 ≤ (N ^ 2)⁻¹ by positivity]

end Erdos1045.EvenTrial
