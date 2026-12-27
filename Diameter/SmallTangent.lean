module

public import Diameter.PerimeterPrice
import Diameter.BuildAfterSmallSineBounds

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Real Finset

theorem mass_log_le {x t r R : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hr : 0 < r) (hR : 0 < R) :
    r*t*(log (x/t) - log (r/R)) ≤ R*x-r*t := by
  have hp := div_pos hx ht
  have hq := div_pos hr hR
  rw [← log_div hp.ne' hq.ne']
  apply le_trans (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hq))
    (mul_pos hr ht).le)
  apply le_of_eq
  field_simp

variable {ι : Type*} {s : Finset ι}

def radius (r t : ℝ) := 1 + (r-1)*t

def cost (r t u : ℝ) := (r*u) / (2*(1-t))

theorem radius_pos {r : ℝ} {t : ι → ℝ} (hr : 0 < r) (ht : ∀ i ∈ s, 0 < t i)
    (hT : ∑ i ∈ s, t i < 1) : 0 < radius r (∑ i ∈ s, t i) := by
  have hp := sum_nonneg (s := s) fun i hi => (ht i hi).le
  unfold radius
  linarith [mul_nonneg hr.le hp]

theorem log_loss {d D T : ℝ} (hd : 0 < d) (hD : 0 < D)
    (he : d^2 = D^2 * (1-T)) : T < 1 ∧ log d = log D + log (1-T) / 2 := by
  have ht := pos_of_mul_pos_right (he ▸ sq_pos_of_pos hd : 0 < D^2 * (1-T))
    (sq_nonneg D)
  have hl := congrArg log he
  rw [log_mul (sq_pos_of_pos hD).ne' ht.ne',log_pow,log_pow] at hl
  push_cast at hl
  exact ⟨by linarith,by linarith⟩

/-- Tangency in the logarithms of the loss terms. Each loss can be a
separate variable, and the reference does not need to close. -/
theorem tangent {d D r : ℝ} {t u : ι → ℝ} (hd : 0 < d) (hD : 0 < D)
    (he : d^2 = D^2 * (1-∑ i ∈ s, t i))
    (ht : ∀ i ∈ s, 0 < t i) (hu : ∀ i ∈ s, 0 < u i)
    (hU : ∑ i ∈ s, u i < 1) (hr : 0 < r) :
    let U := ∑ i ∈ s, u i
    let R := radius r U
    log d ≤ log D + log ((1-U)/R) / 2 +
      ∑ i ∈ s, cost r U (u i) * (log (r/R) - log (t i / u i)) := by
  intro U R
  have hR : 0 < R := radius_pos hr hu hU
  have hp : 0 < 1-U := sub_pos.mpr hU
  obtain ⟨hT,hl⟩ := log_loss hd hD he
  have h₀ := mass_log_le (sub_pos.mpr hT) hp zero_lt_one hR
  rw [one_mul,log_div (sub_pos.mpr hT).ne' hp.ne',log_div one_ne_zero hR.ne',
    log_one] at h₀
  have h₁ : (∑ i ∈ s, r*u i*(log (t i/u i)-log (r/R))) ≤
      R * (∑ i ∈ s, t i) - r*U := by
    unfold U
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun i hi => mass_log_le (ht i hi) (hu i hi) hr hR
  have hs : 2*(1-U) * (∑ i ∈ s, cost r U (u i) * (log (r/R) - log (t i / u i))) =
      -∑ i ∈ s, r*u i*(log (t i/u i)-log (r/R)) := by
    rw [mul_sum,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold cost
    field_simp
    ring
  rw [hl,log_div hp.ne' hR.ne']
  apply le_of_mul_le_mul_left _ (show 0 < 2*(1-U) by positivity)
  have hr' : R = 1-U+r*U := by unfold R radius; ring
  linarith

theorem loss_zero_price {d D T : ℝ} (hd : 0 < d) (hD : 0 < D)
    (he : d^2 = D^2 * (1-T)) (ht : 0 ≤ T) : log d ≤ log D := by
  obtain ⟨hlt,hl⟩ := log_loss hd hD he
  linarith [log_le_sub_one_of_pos (sub_pos.mpr hlt)]

end Erdos1045.Sine
