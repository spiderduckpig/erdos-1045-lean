module

public import Diameter.FiltersCross
public import Diameter.TailCenter

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

open Finset Real Spectral

variable {n m : ℕ} [NeZero n]

theorem period_variance (hn : 4 ≤ n) (hm : n = 2*m) (t : ZMod n → ℝ)
    (hp : ∀ i, t (i+m) = t i) (h₀ : ∑ i, t i = 0) :
    ((n:ℝ)-2) * (∑ i, t i ^ 2) ≤ energy (Tail.realList t) := by
  have hv : ∑ i, t i^2 = n * ∑ l, ‖hat (Tail.realList t) l‖^2 := by
    rw [Tail.real_parseval, mul_inv_cancel_left₀ (NeZero.ne (n:ℝ))]
  rw [hv, energy_eq_sum, mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun l _ => ?_
  by_cases hi : 2 ≤ l.val ∧ l.val + 2 ≤ n
  · have hl : 2 ≤ (l.val:ℝ) := by exact_mod_cast hi.1
    have hu : (l.val:ℝ) + 2 ≤ n := by exact_mod_cast hi.2
    have he : 2 * ((n:ℝ)-2) ≤ (l.val:ℝ) * (n-l.val) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
    linarith only [mul_le_mul_of_nonneg_right he
      (show 0 ≤ (n:ℝ) * ‖hat (Tail.realList t) l‖^2 by positivity)]
  have h₁ := Tail.hat_period_one (v := Tail.realList t) hm (fun i => by simp [Tail.realList, hp])
  have h : hat (Tail.realList t) l = 0 := by
    by_cases h : l = 0
    · simp [h, hat_zero, Tail.realList, ← Complex.ofReal_sum, h₀]
    rcases eq_one_or_neg_one h hi with he | he
    · rwa [he]
    · rw [he, Tail.realList_neg, h₁, map_zero]
  simp [h]

structure Angular (θ : ZMod n → ℝ) (τ t S : ℝ) : Prop where
  order : 34 ≤ n
  turn : ∀ i, |θ i| ≤ τ
  small : τ ≤ 0.057
  ratio : τ ≤ t * (1-τ^2/2)
  cap : t ≤ 0.06
  positive : 0 ≤ t
  center : ∑ i, Real.sin (θ i) = 0
  norm : 0 ≤ S
  value : energy (Tail.realList (Spectral.turn θ)) = S^2
  gap : ((n:ℝ)-2) * (∑ i, (Real.sin (θ i))^2) ≤ S^2

namespace Angular

variable {θ : ZMod n → ℝ} {τ t S : ℝ} (h : Angular θ τ t S)

include h

theorem distortion (i j : ZMod n) :
    |Spectral.loss θ i - Spectral.loss θ j| ≤ t * |sin (θ i) - sin (θ j)| := by
  have h₁ := h.ratio.trans (mul_le_mul_of_nonneg_left
    (one_sub_sq_div_two_le_cos (x := τ)) h.positive)
  have h₂ := turn_lower (h.turn i) (h.turn j) (by linarith only [h.small, Real.pi_gt_three])
  exact (loss_upper (h.turn i) (h.turn j)).trans (by
    linarith only [mul_le_mul_of_nonneg_right h₁ (abs_nonneg (θ i - θ j)),
      mul_le_mul_of_nonneg_left h₂ h.positive])

theorem loss_size (i : ZMod n) :
    (Spectral.loss θ i)^2 ≤ t^2/4 * (sin (θ i))^2 := by
  have h₁ := h.ratio.trans (mul_le_mul_of_nonneg_left
    (one_sub_sq_div_two_le_cos (x := τ)) h.positive)
  have h₂ := turn_lower (h.turn i)
    (show |(0:ℝ)| ≤ τ by simpa using (abs_nonneg _).trans (h.turn i))
    (by linarith only [h.small, Real.pi_gt_three])
  rw [sin_zero, sub_zero, sub_zero] at h₂
  have h₃ : τ * |θ i| ≤ t * |sin (θ i)| := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (abs_nonneg (θ i)),
      mul_le_mul_of_nonneg_left h₂ h.positive]
  have h₄ := pow_le_pow_left₀ (mul_nonneg ((abs_nonneg _).trans (h.turn i))
    (abs_nonneg (θ i))) h₃ 2
  rw [mul_pow, mul_pow, sq_abs, sq_abs] at h₄
  exact (loss_point (h.turn i)).trans (by linarith only [h₄])

theorem radial :
    realEnergy (tangent (Spectral.loss θ)) ≤ t^2*S^2 ∧
    imagEnergy (tangent (Spectral.loss θ)) ≤ (0.365*t*S)^2 := by
  have hv := h.value
  have ht := h.positive
  constructor
  · refine (tangent_real_le _).trans ?_
    have h₁ := compare_energy (Spectral.loss θ) (Spectral.turn θ)
      (a := 1) (b := t) zero_le_one (fun i j => by rw [one_mul]; exact h.distortion i j)
    rw [one_pow, one_mul] at h₁
    rw [← hv]
    exact h₁
  · refine (tangent_imag_le _).trans ?_
    have h₁ := sum_le_sum (s := univ) fun i _ => h.loss_size i
    rw [← mul_sum] at h₁
    have h₂ : 34 ≤ (n:ℝ) := by exact_mod_cast h.order
    have h₃ : (n:ℝ) * (∑ i, sin (θ i)^2) ≤ 17/16 * S^2 := by
      linarith only [h.gap, mul_le_mul_of_nonneg_right h₂
        (show 0 ≤ ∑ i, sin (θ i)^2 by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      mul_le_mul_of_nonneg_left h₃ (sq_nonneg t), sq_nonneg (t*S)]

theorem mixed : - (0.73*t*S^2) ≤ mixedAngle (Spectral.turn θ) (Spectral.loss θ) := by
  have h₁ : realEnergy (tangent (Spectral.turn θ)) ≤ S^2 :=
    (tangent_real_le _).trans_eq h.value
  have ht := h.positive
  have hs := h.norm
  have h₂ := mixedAngle_le _ _ h₁ h.radial.2 hs (by positivity)
  linarith only [(abs_le.mp h₂).1]

theorem size : energy (angleField θ) ≤ ((1+t)*S)^2 := by
  obtain ⟨hr,hi⟩ := angle_energies θ
  rw [← real_add_imag_energy, hr, hi]
  have he := tangent_energy (Spectral.turn θ)
  rw [show (∑ i, Spectral.turn θ i) = 0 from h.center, ← real_add_imag_energy] at he
  have hv : energy (fun i => (Spectral.turn θ i : ℂ)) = S^2 := h.value
  rw [hv] at he
  have h₁ := mul_le_mul_of_nonneg_right h.cap h.positive
  linarith only [he, h.mixed, h.radial.1, h.radial.2,
    show 0 ≤ ∑ i, Spectral.turn θ i ^ 2 by positivity,
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg S), mul_nonneg h.positive (sq_nonneg S)]

/-- One angular price works for all frequencies, including the half-period. -/
theorem penalty {l k A c : ℝ} (hl : 0 ≤ l) (hk : l ≤ k) (hc : 0 ≤ c)
    (hd : n*l + ((n:ℝ)-2)*k - 2*((n:ℝ)-1) ≤ 4*((n:ℝ)-2)*c)
    (ha : A + c + k*t^2 + 0.73*(k-l)*t ≤ l) :
    (∑ a, ∑ i, (chord (angleField θ) a i).re) +
      k * imagEnergy (angleField θ) - l * realEnergy (angleField θ) ≤ - A*S^2 := by
  obtain ⟨hr,hi⟩ := angle_energies θ
  rw [angle_linear, hr, hi, tangent_imag (Spectral.turn θ), tangent_real (Spectral.turn θ),
    show (∑ i, Spectral.turn θ i) = 0 from h.center,
    show energy (fun i => (Spectral.turn θ i : ℂ)) = S^2 from h.value]
  have hp := sum_le_sum (s := univ) fun i _ =>
    show sin (θ i)^2 ≤ 2*(1-cos (θ i)) by
      linarith only [sin_sq_add_cos_sq (θ i), sq_nonneg (1-cos (θ i))]
  rw [← mul_sum] at hp
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := h.order; omega)
  have hr₀ : 0 ≤ imagEnergy (tangent (Spectral.loss θ)) := by unfold imagEnergy; positivity
  simp only [Spectral.turn]
  linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hn),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ ∑ i, sin (θ i)^2 by positivity),
    mul_le_mul_of_nonneg_left h.gap hc, mul_le_mul_of_nonneg_right ha (sq_nonneg S),
    mul_nonneg hl hr₀, mul_le_mul_of_nonneg_left h.radial.1 (hl.trans hk),
    mul_le_mul_of_nonneg_left h.mixed (sub_nonneg.mpr hk)]

end Angular
end Erdos1045.Filters
