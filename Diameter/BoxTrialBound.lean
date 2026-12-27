module

public import Diameter.Defs
public import Diameter.BoxPrices
public import Diameter.BoxPower
public import Diameter.BoxTransfer

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Real Spectral Word

theorem amplitude_lower {n : ℕ} (hn : 2 ≤ n) : π / 2 ≤ amplitude n := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hp : (0 : ℝ) < n := by linarith
  have hu : π / (2 * (n : ℝ)) < π / 2 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)]
    nlinarith [mul_lt_mul_of_pos_left hn' pi_pos]
  calc
    π / 2 = (n : ℝ) * (π / (2 * n)) := by field_simp
    _ ≤ amplitude n := mul_le_mul_of_nonneg_left (le_tan (by positivity) hu) hp.le

theorem cos_half_bound {x : ℝ} (hx : 0 ≤ x) (h : π * x ≤ 1) :
    cos (π * x / 2) ≤ 1 - 1.19 * x ^ 2 := by
  have h₀ : 0 ≤ π * x / 4 := by positivity
  have h₁ : (π * x / 4) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    pow_le_pow_left₀ h₀ (by linarith) 2
  have h₂ : 0.772 * x ≤ sin (π * x / 4) := by
    apply le_trans _ (sin_ge_sub_cube h₀)
    linarith [mul_le_mul_of_nonneg_right h₁ h₀, mul_le_mul_of_nonneg_right pi_gt_d2.le hx]
  rw [show π * x / 2 = 2 * (π * x / 4) by ring, cos_two_mul_eq_one_sub]
  linarith [pow_le_pow_left₀ (show 0 ≤ 0.772 * x by positivity) h₂ 2, sq_nonneg x]

theorem sinc_ratio_bound {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hx' : x ≤ 1 / 3)
    (hm : 3 * a ≤ π * x) (h : π * x ≤ 1) :
    a * sin (π * x) ≤ π * x * (1 - x ^ 2) * sin a := by
  have h₀ : 0 ≤ cos (π * x / 2) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, mul_nonneg pi_pos.le hx],
      by linarith [pi_gt_three]⟩
  have h₁ : sin (π * x) ≤ π * x * (1 - 1.19 * x ^ 2) := by
    calc
      _ = 2 * sin (π * x / 2) * cos (π * x / 2) := by rw [← sin_two_mul]; ring_nf
      _ ≤ π * x * cos (π * x / 2) := mul_le_mul_of_nonneg_right
        (by linarith [sin_le (by positivity : 0 ≤ π * x / 2)]) h₀
      _ ≤ _ := mul_le_mul_of_nonneg_left (cos_half_bound hx h) (by positivity)
  have h₂ : a ^ 2 ≤ 1.14 * x ^ 2 := by
    have h₃ : 3 * a ≤ 3.15 * x := hm.trans (mul_le_mul_of_nonneg_right pi_lt_d2.le hx)
    linarith [pow_le_pow_left₀ (show 0 ≤ 3 * a by positivity) h₃ 2, sq_nonneg x]
  have h₃ : a * (1 - 0.19 * x ^ 2) ≤ sin a := by
    linarith [mul_le_mul_of_nonneg_left h₂ ha.le, sin_ge_sub_cube ha.le]
  have h₄ : 0 ≤ 1 - x ^ 2 := by nlinarith
  calc
    _ ≤ a * (π * x * (1 - 1.19 * x ^ 2)) := mul_le_mul_of_nonneg_left h₁ ha.le
    _ ≤ π * x * (1 - x ^ 2) * (a * (1 - 0.19 * x ^ 2)) := by
      linarith [show 0 ≤ π * a * x ^ 5 by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)

theorem u_trial_bound {n p : ℕ} (hp : 3 ≤ p) (hn : 13 * p ≤ 4 * n) :
    u n p ≤ (p : ℝ) * (1 - ((p : ℝ) / n) ^ 2) := by
  have hpn : 13 * (p : ℝ) ≤ 4 * n := by exact_mod_cast hn
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hn' : 0 < (n : ℝ) := by linarith
  have h₀ : (p : ℝ) / n ≤ 1 / 3 := by rw [div_le_iff₀ hn']; linarith
  have h₁ : π * ((p : ℝ) / n) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hn']
    linarith [mul_le_mul_of_nonneg_right pi_lt_d2.le (show (0 : ℝ) ≤ p by positivity)]
  have h₂ : 3 * (π / n) ≤ π * ((p : ℝ) / n) := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [pi_pos]) hn'.le
  have he := sinc_ratio_bound (by positivity : 0 < π / n) (by positivity) h₀ h₂ h₁
  rw [u, div_le_iff₀ (sine_pos (by decide) (by omega))]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < π / n)
  unfold sine
  rw [Nat.cast_one, mul_one, mul_div_assoc]
  exact he.trans_eq (by ring)

theorem u_trial_fourth {n p : ℕ} (hp : 3 ≤ p) (hn : 13 * p ≤ 4 * n) :
    u n p ^ 4 ≤ (p : ℝ) ^ 4 * (1 - 3 * ((p : ℝ) / n) ^ 2) := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hn' : 13 * (p : ℝ) ≤ 4 * n := by exact_mod_cast hn
  have hN : (0 : ℝ) < n := by linarith
  have h₁ : (p : ℝ) / n ≤ 1 / 3 := by rw [div_le_iff₀ hN]; linarith
  have h₂ := u_pos (n := n) (j := p) (by omega) (by omega)
  apply (pow_le_pow_left₀ h₂.le (u_trial_bound hp hn) 4).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hx : 0 ≤ (p : ℝ) / n := by positivity
  generalize (p : ℝ) / n = x at h₁ hx ⊢
  have h₃ : x ^ 2 ≤ 1 / 9 := by nlinarith
  have h₄ : 0 ≤ x ^ 2 * (1 - 6 * x ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
  have h₅ : 0 ≤ x ^ 6 * (4 - x ^ 2) := mul_nonneg (by positivity) (by linarith)
  linarith

theorem gamma_trial {n p : ℕ} (hp : 3 ≤ p) (hn : p + 3 ≤ n) :
    ((1 / ((p : ℝ) + 1) - 1 / n) * (p : ℝ) ^ 2) / (u n p) ^ 2 ≤ g n p := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hn' : (p : ℝ) + 3 ≤ n := by exact_mod_cast hn
  have hN : 0 < (n : ℝ) := by linarith
  have h₁ := u_pos (n := n) (j := p) (by omega) (by omega)
  have h₂ := u_pos (n := n) (j := p + 1) (by omega) (by omega)
  have h₃ := u_pos (n := n) (j := p - 1) (by omega) (by omega)
  have hs := sine_pos (n := n) (j := 1) (by decide) (by omega)
  have he : u n (p + 1) * u n (p - 1) = u n p ^ 2 - 1 := by
    have ht := sine_pair n (p - 1)
    rw [show p - 1 + 2 = p + 1 by omega, show p - 1 + 1 = p by omega] at ht
    unfold u
    field_simp
    linarith
  have hu : u n p ≤ (p : ℝ) :=
    (div_le_iff₀ hs).mpr (sine_le_mul (by omega) (by omega))
  have hu' : u n p ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ h₁.le hu 2
  have hd : 0 < (n : ℝ) - p - 1 := by linarith
  rw [g, ite_eq_left ⟨by omega, by omega⟩]
  field_simp
  rw [mul_assoc _ (u n (p + 1)), he]
  linarith only [mul_le_mul_of_nonneg_left hu' hd.le]

end Erdos1045.Box
