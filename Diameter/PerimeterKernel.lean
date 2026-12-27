module

public import Diameter.PerimeterBridge

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter

open Real Finset

theorem angle_sub {j k : ℕ} (n : ℕ) (hj : j ≤ k) :
    angle n (k - j) = angle n k - angle n j := by
  unfold angle
  rw [Nat.cast_sub hj, mul_sub, sub_div]

theorem angle_mul (n k : ℕ) : angle n k = (k : ℝ) * angle n 1 := by
  unfold angle
  push_cast
  ring

private theorem splitZ_step (a t x : ℝ) :
    2 * sin a * (sin t * sin (x - t)) =
      (sin (2 * (t + a) - x - a) - sin (2 * t - x - a)) / 2 - sin a * cos x := by
  have h₁ := Real.two_mul_sin_mul_sin t (x - t)
  rw [show t - (x - t) = 2 * t - x by ring, show t + (x - t) = x by ring] at h₁
  rw [sin_sub_sin, show (2 * (t + a) - x - a - (2 * t - x - a)) / 2 = a by ring,
    show (2 * (t + a) - x - a + (2 * t - x - a)) / 2 = 2 * t - x by ring]
  linear_combination sin a * h₁

/-- Closed form for the sine-split denominator with no division by the first sine. -/
theorem splitZ_identity (n k : ℕ) (hk : 1 ≤ k) :
    2 * sin (angle n 1) * splitZ n k =
      sin (angle n k) * cos (angle n 1) - k * sin (angle n 1) * cos (angle n k) := by
  let f (j : ℕ) := sin (2 * angle n j - angle n k - angle n 1)
  have he (j : ℕ) (hj : j ∈ Ico 1 k) :
      2 * sin (angle n 1) * (sin (angle n j) * sin (angle n (k-j))) =
      (f (j+1) - f j) / 2 - sin (angle n 1) * cos (angle n k) := by
    unfold f
    rw [angle_sub n (mem_Ico.mp hj).2.le, angle_add]
    exact splitZ_step _ _ _
  have h₁ : f 1 = -sin (angle n k - angle n 1) := by
    unfold f
    rw [show 2 * angle n 1 - angle n k - angle n 1 = -(angle n k - angle n 1) by ring, sin_neg]
  have h₂ : f k = sin (angle n k - angle n 1) := by
    unfold f
    rw [show 2 * angle n k - angle n k - angle n 1 = angle n k - angle n 1 by ring]
  unfold splitZ
  rw [Finset.mul_sum, sum_congr rfl he, sum_sub_distrib, ← Finset.sum_div, sum_Ico_sub f hk,
    h₁, h₂, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one, sin_sub]
  ring

/-- A price checked at a larger lag is valid throughout the shorter interval. -/
theorem simple_of_upper {a c p : ℝ} (ha : 0 < a) (hac : a ≤ c) (hc : c < π / 2)
    (hp : 0 < p) (ht : sin c ≤ p * cos c)
    (he : π / 2 - c ≤ p * log (1 + cos c / (sin c * p))) :
    Simple a (sin a * p) := by
  have hsin (t : ℝ) (ht' : t ∈ Set.Icc a c) : 0 < sin t :=
    sin_pos_of_pos_of_lt_pi (ha.trans_le ht'.1) (by linarith [ht'.2, pi_pos])
  have hcos (t : ℝ) (ht' : t ∈ Set.Icc a c) : 0 < cos t :=
    cos_pos_of_mem_Ioo ⟨by linarith [ht'.1, pi_pos], ht'.2.trans_lt hc⟩
  have htan (t : ℝ) (ht' : t ∈ Set.Icc a c) : sin t ≤ p * cos t :=
    (sin_mono (ha.le.trans ht'.1) hc.le ht'.2).trans
      (ht.trans (mul_le_mul_of_nonneg_left (cos_anti (ha.le.trans ht'.1) hc.le ht'.2) hp.le))
  let f (t : ℝ) := p * log (1 + cos t / (sin t * p)) + t
  let g (t : ℝ) := (cos t * (sin t - p * cos t)) / (sin t * (sin t * p + cos t))
  have hd (t : ℝ) (ht' : t ∈ Set.Icc a c) : HasDerivAt f (g t) t := by
    have hs := hsin t ht'
    have hco := hcos t ht'
    have hden : 0 < 1 + cos t / (sin t * p) := by positivity
    have h₁ := ((hasDerivAt_cos t).fun_div ((hasDerivAt_sin t).mul_const p)
      (mul_pos hs hp).ne').const_add 1
    refine (((h₁.log hden.ne').const_mul p).add (hasDerivAt_id' t)).congr_deriv ?_
    unfold g
    field_simp
    ring
  obtain ⟨t, ht', hf⟩ := mean_value hac hd
  have hg : g t ≤ 0 := by
    have hs := hsin t ht'
    have hco := hcos t ht'
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hco.le (sub_nonpos.mpr (htan t ht'))) (by positivity)
  have hs := hsin a ⟨le_rfl, hac⟩
  have hfc := hf.trans_le (mul_nonpos_of_nonpos_of_nonneg hg (sub_nonneg.mpr hac))
  unfold f at hfc
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left (htan a ⟨le_rfl, hac⟩) hs.le
    nlinarith
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hs.le

end Erdos1045.Perimeter
