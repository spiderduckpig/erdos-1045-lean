module

public import Diameter.Perimeter
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter

open Real Set

/-- A closed-interval version of the mean value theorem in product form. -/
theorem mean_value {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) :
    ∃ x ∈ Icc a b, f b - f a = f' x * (b - a) := by
  rcases hab.eq_or_lt with h | h
  · subst b
    exact ⟨a, ⟨le_rfl, le_rfl⟩, by simp⟩
  obtain ⟨x, hx, h'⟩ := exists_hasDerivAt_eq_slope f f' h
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t ⟨ht.1.le, ht.2.le⟩)
  exact ⟨x, ⟨hx.1.le, hx.2.le⟩, ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp h').symm⟩

theorem sin_mono {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ π / 2) (huv : u ≤ v) :
    sin u ≤ sin v :=
  sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hv huv

theorem cos_anti {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ π / 2) (huv : u ≤ v) :
    cos v ≤ cos u :=
  cos_le_cos_of_nonneg_of_le_pi hu (by linarith [pi_pos]) huv

theorem cos_tangent {u v : ℝ} (hu : u ∈ Icc 0 (π / 2)) (hv : v ∈ Icc 0 (π / 2)) :
    cos v - cos u ≤ -sin u * (v - u) := by
  have hd : ∀ x : ℝ, HasDerivAt cos ((fun t => -sin t) x) x := hasDerivAt_cos
  rcases le_total u v with h | h
  · obtain ⟨x, hx, he⟩ := mean_value (f' := fun t => -sin t) h (fun t _ => hd t)
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (neg_le_neg (sin_mono hu.1 (hx.2.trans hv.2) hx.1)) (sub_nonneg.mpr h)
  · obtain ⟨x, hx, he⟩ := mean_value (f' := fun t => -sin t) h (fun t _ => hd t)
    have ht := mul_le_mul_of_nonneg_right
      (sin_mono (hv.1.trans hx.1) hu.2 hx.2) (sub_nonneg.mpr h)
    linarith

/-- The angular error in the paired projection formula. -/
def D (c x v : ℝ) : ℝ := x * (cos v - cos c) + sin c * (v - c)

/-- The best lower bound on a multiple of entropy minus the angular error at fixed v. -/
def slack (c K v : ℝ) : ℝ :=
  K * log ((K + cos c - cos v) / K) - sin c * (v - c)

def slope (c K v : ℝ) : ℝ := K * sin v / (K + cos c - cos v) - sin c

/-- Factor of the derivative numerator after removing the zero at the reference angle. -/
def factor (c K v : ℝ) : ℝ := K * (cos c + cos v) - sin c * (sin c + sin v)

structure Valid (c K : ℝ) : Prop where
  pos : 0 < c
  lt : c < π / 2
  bound : sin c ^ 2 ≤ K * cos c

variable {c K x v : ℝ}

theorem Valid.sin_pos (h : Valid c K) : 0 < sin c :=
  sin_pos_of_pos_of_lt_pi h.pos (by linarith [h.lt, pi_pos])

theorem Valid.cos_pos (h : Valid c K) : 0 < cos c :=
  cos_pos_of_mem_Ioo ⟨by linarith [h.pos, pi_pos], h.lt⟩

theorem Valid.K_pos (h : Valid c K) : 0 < K :=
  pos_of_mul_pos_left ((sq_pos_of_pos h.sin_pos).trans_le h.bound) h.cos_pos.le

theorem Valid.mem (h : Valid c K) : c ∈ Icc 0 (π / 2) := ⟨h.pos.le, h.lt.le⟩

theorem Valid.den_pos (h : Valid c K) (v : ℝ) : 0 < K + cos c - cos v := by
  have hcos : cos c < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl 0) h.lt.le h.pos
  have h1 : 1 < K + cos c := by
    apply lt_of_mul_lt_mul_right _ h.cos_pos.le
    nlinarith [h.bound, sin_sq_add_cos_sq c]
  linarith [cos_le_one v]

theorem Valid.hasDerivAt_slack (h : Valid c K) (t : ℝ) :
    HasDerivAt (slack c K) (slope c K t) t := by
  have hp := h.den_pos t
  have hk := h.K_pos
  have h1 := (((hasDerivAt_cos t).const_sub (K + cos c)).div_const K).log
    (div_pos hp hk).ne'
  have h2 := (h1.const_mul K).sub (((hasDerivAt_id' t).sub_const c).const_mul (sin c))
  unfold slack slope
  convert h2 using 1
  field_simp

theorem Valid.price (h : Valid c K) (hx : 0 < x) (v : ℝ) :
    D c x v + slack c K v ≤ K * phi x := by
  have hp := h.den_pos v
  have hk := h.K_pos
  have hlog := log_le_sub_one_of_pos (mul_pos hx (div_pos hp hk))
  rw [Real.log_mul hx.ne' (div_pos hp hk).ne'] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog hk.le
  have he : K * (x * ((K + cos c - cos v) / K) - 1) =
      K * x - K - x * (cos v - cos c) := by field_simp; ring
  rw [he] at hm
  unfold D slack phi
  linarith

theorem Valid.slope_factor (h : Valid c K) (v : ℝ) :
    slope c K v * ((K + cos c - cos v) * (cos c + cos v)) =
      (sin v - sin c) * factor c K v := by
  have hd := (h.den_pos v).ne'
  unfold slope factor
  rw [← mul_assoc, sub_mul, div_mul_cancel₀ _ hd]
  linear_combination (sin c) * (sin_sq_add_cos_sq v) - (sin c) * (sin_sq_add_cos_sq c)

theorem Valid.slope_mul_pos (h : Valid c K) (hv : v ∈ Icc 0 (π / 2)) :
    0 < (K + cos c - cos v) * (cos c + cos v) := by
  have hc : 0 ≤ cos v := cos_nonneg_of_mem_Icc ⟨by linarith [hv.1, pi_pos], hv.2⟩
  exact mul_pos (h.den_pos v) (add_pos_of_pos_of_nonneg h.cos_pos hc)

theorem Valid.factor_anti (h : Valid c K) :
    AntitoneOn (factor c K) (Icc 0 (π / 2)) := by
  intro u hu v hv huv
  unfold factor
  exact sub_le_sub
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (cos_anti hu.1 hv.2 huv)) h.K_pos.le)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (sin_mono hu.1 hv.2 huv)) h.sin_pos.le)

theorem Valid.factor_self (h : Valid c K) : 0 ≤ factor c K c := by
  unfold factor
  nlinarith [h.bound]

theorem Valid.slope_nonpos (h : Valid c K) (hv : v ∈ Icc 0 c) : slope c K v ≤ 0 := by
  have hv' : v ∈ Icc 0 (π / 2) := ⟨hv.1, hv.2.trans h.lt.le⟩
  apply nonpos_of_mul_nonpos_left _ (h.slope_mul_pos hv')
  rw [h.slope_factor]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (sin_mono hv.1 h.lt.le hv.2))
    (h.factor_self.trans (h.factor_anti hv' h.mem hv.2))

theorem Valid.slack_anti (h : Valid c K) : AntitoneOn (slack c K) (Icc 0 c) := by
  intro u hu v hv huv
  obtain ⟨t, ht, he⟩ := mean_value huv (fun t _ => h.hasDerivAt_slack t)
  exact sub_nonpos.mp (he.trans_le (mul_nonpos_of_nonpos_of_nonneg
    (h.slope_nonpos ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩) (sub_nonneg.mpr huv)))

theorem Valid.slack_self (h : Valid c K) : slack c K c = 0 := by
  simp [slack, h.K_pos.ne']

theorem Valid.slack_left (h : Valid c K) (hv : v ∈ Icc 0 c) : 0 ≤ slack c K v := by
  rw [← h.slack_self]
  exact h.slack_anti hv ⟨h.pos.le, le_rfl⟩ hv.2

theorem Valid.slack_right (h : Valid c K) (hv : v ∈ Icc c (π / 2))
    (hf : 0 ≤ factor c K v) : 0 ≤ slack c K v := by
  have hv' : v ∈ Icc 0 (π / 2) := ⟨h.pos.le.trans hv.1, hv.2⟩
  obtain ⟨t, ht, he⟩ := mean_value hv.1 (fun t _ => h.hasDerivAt_slack t)
  have ht' : t ∈ Icc 0 (π / 2) := ⟨h.pos.le.trans ht.1, ht.2.trans hv.2⟩
  have hs : 0 ≤ slope c K t := by
    apply nonneg_of_mul_nonneg_left _ (h.slope_mul_pos ht')
    rw [h.slope_factor]
    exact mul_nonneg (sub_nonneg.mpr (sin_mono h.pos.le ht'.2 ht.1))
      (hf.trans (h.factor_anti ht' hv' ht.2))
  rw [h.slack_self, sub_zero] at he
  exact he.symm ▸ mul_nonneg hs (sub_nonneg.mpr hv.1)

theorem Valid.slack_nonneg (h : Valid c K) (hv : v ∈ Icc 0 (π / 2))
    (hend : sin c * (π / 2 - c) ≤ K * log (1 + cos c / K)) : 0 ≤ slack c K v := by
  rcases le_total v c with hvc | hcv
  · exact h.slack_left ⟨hv.1, hvc⟩
  rcases le_total 0 (factor c K v) with hf | hf
  · exact h.slack_right ⟨hcv, hv.2⟩ hf
  have hT : 0 ≤ slack c K (π / 2) := by
    unfold slack
    rw [cos_pi_div_two, sub_zero, add_div, div_self h.K_pos.ne']
    exact sub_nonneg.mpr hend
  obtain ⟨t, ht, he⟩ := mean_value hv.2 (fun t _ => h.hasDerivAt_slack t)
  have ht' : t ∈ Icc 0 (π / 2) := ⟨hv.1.trans ht.1, ht.2⟩
  have hs : slope c K t ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ (h.slope_mul_pos ht')
    rw [h.slope_factor]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (sin_mono h.pos.le ht.2 (hcv.trans ht.1)))
      ((h.factor_anti hv ht' ht.1).trans hf)
  exact hT.trans (sub_nonpos.mp (he.trans_le
    (mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hv.2))))

/-- Price criterion with no compensation from the other child. -/
theorem D_le_price (h : Valid c K) (hx : 0 < x) (hv : v ∈ Icc 0 (π / 2))
    (hend : sin c * (π / 2 - c) ≤ K * log (1 + cos c / K)) :
    D c x v ≤ K * phi x :=
  (le_add_of_nonneg_right (h.slack_nonneg hv hend)).trans (h.price hx v)

end Erdos1045.Perimeter
