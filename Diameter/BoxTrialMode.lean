module

public import Diameter.Defs
public import Diameter.BoxTrialBound

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Real Spectral Word

def bracket (m p : ℕ) : ℝ :=
  3 - 2 * (cos (wave (2 * m) p (width m)) +
    cos (wave (2 * m) p (↑(m - 2 * width m) : ℤ)) +
    cos (wave (2 * m) p (width m)))

theorem bracket_lower {m j : ℕ} (hm : 3 ≤ m) (hj : Odd j) :
    9 * (1 - 3 * (((3 * j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) ^ 2) ≤ bracket m (3 * j) := by
  let n : ℕ := 2 * m
  let p : ℕ := 3 * j
  let x : ℝ := (p : ℝ) / n
  let e : ℝ := 2 * π / 3 * x * (3 * (width m : ℝ) - m)
  have hn : (0 : ℝ) < n := by dsimp [n]; positivity
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he : (3 * (width m : ℝ) - m) ^ 2 ≤ 1 := by
    have h₁ : 3 * (width m : ℝ) ≤ m + 1 := by
      exact_mod_cast (show 3 * width m ≤ m + 1 by unfold width; omega)
    have h₂ : (m : ℝ) ≤ 3 * width m + 1 := by
      exact_mod_cast (show m ≤ 3 * width m + 1 by unfold width; omega)
    nlinarith
  have he' : e ^ 2 ≤ 4.5 * x ^ 2 := by
    have hπ : (2 * π / 3) ^ 2 ≤ 4.5 := by linarith [pi_sq_le_ten]
    unfold e
    rw [mul_pow, mul_pow]
    exact (mul_le_of_le_one_right (by positivity) he).trans
      (mul_le_mul_of_nonneg_right hπ (sq_nonneg _))
  have h₁ : wave n p (width m) = e + j * π := by
    unfold wave angle e x n p
    push_cast
    field_simp
    ring
  have h₂ : wave n p (↑(m - 2 * width m) : ℤ) = -2 * e + j * π := by
    unfold wave angle e x n p
    rw [Nat.cast_sub (show 2 * width m ≤ m by unfold width; omega)]
    push_cast
    field_simp
    ring
  change 9 * (1 - 3 * x ^ 2) ≤ 3 - 2 *
    (cos (wave n p (width m)) + cos (wave n p (↑(m - 2 * width m) : ℤ)) +
      cos (wave n p (width m)))
  rw [h₁, h₂, cos_add_nat_mul_pi, cos_add_nat_mul_pi, hj.neg_one_pow]
  linarith [one_sub_sq_div_two_le_cos (x := e), one_sub_sq_div_two_le_cos (x := -2 * e)]

theorem power_trial {m p : ℕ} (hm : 3 ≤ m) (hp : Odd p) (hn : p < 2 * m) :
    bracket m p / u (2 * m) p ^ 2 ≤ power (field (canonical m)) p := by
  let _ : NeZero m := ⟨by omega⟩
  have hN : 0 < ((2 * m : ℕ) : ℝ) := by positivity
  have h₀ := sine_pos (n := 2 * m) (j := 1) (by decide) (by omega)
  have h₁ := sine_pos (n := 2 * m) (j := p) (by obtain ⟨k, hk⟩ := hp; omega) hn
  have hs : width m + (m - 2 * width m) + width m = m :=
    (canonical_lengths hm).2.2.2.1
  have hb : 0 ≤ bracket m p := by
    unfold bracket
    rw [← triple_trig hs hp]
    positivity
  rw [canonical, power_triple hs hp hn]
  change bracket m p / u (2 * m) p ^ 2 ≤
    4 * amplitude (2 * m) ^ 2 /
      (((2 * m : ℕ) : ℝ) ^ 2 * sin (angle (2 * m) p) ^ 2) * bracket m p
  rw [show sin (angle (2 * m) p) = sine (2 * m) p by rw [angle, sine, mul_comm (p : ℝ)]]
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_right _ hb
  have h₂ : ((2 * m : ℕ) : ℝ) * sine (2 * m) 1 ≤ 2 * amplitude (2 * m) := by
    have h' : sine (2 * m) 1 ≤ π / ((2 * m : ℕ) : ℝ) := by
      simpa [sine] using sin_le (by positivity : 0 ≤ π / ((2 * m : ℕ) : ℝ))
    have h'' := (le_div_iff₀ hN).mp h'
    linarith [amplitude_lower (n := 2 * m) (by omega)]
  have h₃ := pow_le_pow_left₀ (mul_pos hN h₀).le h₂ 2
  unfold u
  field_simp
  linarith

theorem trial_mode {m j : ℕ} (hm : 3 ≤ m) (hj : Odd j) (hn : 13 * (3 * j) ≤ 4 * (2 * m)) :
    (1 / (3 * (j : ℝ) + 1) - 1 / ((2 * m : ℕ) : ℝ)) / (j : ℝ) ^ 2 ≤
      gamma (2 * m) (3 * j) * power (field (canonical m)) (3 * j) := by
  let p : ℕ := 3 * j
  let n : ℕ := 2 * m
  have hj' : 0 < j := by obtain ⟨k, hk⟩ := hj; omega
  have hp : 3 ≤ p := by dsimp [p]; omega
  have hp' : Odd p := Odd.mul (by decide : Odd 3) hj
  have hpn : 13 * p ≤ 4 * n := hn
  have hN : p + 3 ≤ n := by omega
  have hN' : (p : ℝ) + 3 ≤ n := by exact_mod_cast hN
  have hn₀ : (0 : ℝ) < n := by positivity
  have hu : 0 < u n p := u_pos (by omega) (by omega)
  have h₀ : 0 ≤ 1 / ((p : ℝ) + 1) - 1 / n := by
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h₁ : (1 / ((p : ℝ) + 1) - 1 / n) * (p : ℝ) ^ 2 / u n p ^ 2 ≤ gamma n p := by
    rw [show n = 2 * m by rfl, gamma_eq_g hp']
    exact gamma_trial hp hN
  have h₂ := (div_le_div_of_nonneg_right (bracket_lower hm hj) (sq_nonneg _)).trans
    (power_trial hm hp' (by change p < n; omega))
  have h₃ := mul_le_mul h₁ h₂
    (show 0 ≤ 9 * (1 - 3 * ((p : ℝ) / n) ^ 2) / u n p ^ 2 by
      have h : (p : ℝ) / n ≤ 1 / 3 := by
        rw [div_le_iff₀ hn₀]
        linarith [show 13 * (p : ℝ) ≤ 4 * n by exact_mod_cast hpn]
      have h' : 0 ≤ (p : ℝ) / n := by positivity
      exact div_nonneg (mul_nonneg (by norm_num) (by nlinarith)) (sq_nonneg _))
    (gamma_nonneg n p)
  apply le_trans _ h₃
  have hp₀ : (0 : ℝ) < p := by positivity
  have hj₀ : (0 : ℝ) < j := by positivity
  have he : (p : ℝ) = 3 * j := by simp [p]
  change (1 / (3 * (j : ℝ) + 1) - 1 / n) / (j : ℝ) ^ 2 ≤
    (1 / ((p : ℝ) + 1) - 1 / n) * (p : ℝ) ^ 2 / u n p ^ 2 *
    (9 * (1 - 3 * ((p : ℝ) / n) ^ 2) / u n p ^ 2)
  rw [← he]
  calc
    _ = (1 / ((p : ℝ) + 1) - 1 / n) * (9 / (p : ℝ) ^ 2) := by rw [he]; field_simp; ring
    _ ≤ (1 / ((p : ℝ) + 1) - 1 / n) *
        ((p : ℝ) ^ 2 * (9 * (1 - 3 * ((p : ℝ) / n) ^ 2)) / u n p ^ 4) := by
      apply mul_le_mul_of_nonneg_left _ h₀
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [u_trial_fourth hp hpn]
    _ = _ := by ring

end Erdos1045.Box
