module

public import Diameter.PerimeterPrice
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter

open Real Set

variable {c d K x v u : ℝ}

/-- Price for long chords, also usable for lengths sufficiently close to one. -/
def Mprice (c : ℝ) : ℝ := 10 * sin c ^ 2 / (9 * cos c)

theorem Mprice_mul (hc : c ∈ Ioo 0 (π / 2)) :
    Mprice c * cos c = (10 / 9) * sin c ^ 2 := by
  have hp : 0 < cos c := cos_pos_of_mem_Ioo ⟨by linarith [hc.1, pi_pos], hc.2⟩
  unfold Mprice
  field_simp

theorem Mprice_valid (hc : c ∈ Ioo 0 (π / 2)) : Valid c (Mprice c) := by
  refine ⟨hc.1, hc.2, ?_⟩
  rw [Mprice_mul hc]
  nlinarith [sq_nonneg (sin c)]

theorem Valid.slope_mono (h : Valid c K) : MonotoneOn (slope c K) (Icc 0 c) := by
  have hd : ∀ t, HasDerivAt (slope c K)
      (K * ((K + cos c) * cos t - 1) / (K + cos c - cos t) ^ 2) t := by
    intro t
    have hh := (((hasDerivAt_sin t).const_mul K).div
      ((hasDerivAt_cos t).const_sub (K + cos c)) (h.den_pos t).ne').sub_const (sin c)
    unfold slope
    convert hh using 1
    congr 1
    linear_combination K * (sin_sq_add_cos_sq t)
  intro u hu v hv huv
  obtain ⟨t, ht, he⟩ := mean_value huv (fun t _ => hd t)
  have h1 : 1 ≤ (K + cos c) * cos c := by nlinarith [h.bound, sin_sq_add_cos_sq c]
  have h2 := h1.trans (mul_le_mul_of_nonneg_left
    (cos_anti (hu.1.trans ht.1) h.lt.le (ht.2.trans hv.2))
    (add_nonneg h.K_pos.le h.cos_pos.le))
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg
    (div_nonneg (mul_nonneg h.K_pos.le (sub_nonneg.mpr h2)) (sq_nonneg _))
    (sub_nonneg.mpr huv))

theorem Valid.slack_tangent (h : Valid c K) (hu : u ∈ Icc 0 c) (hv : v ∈ Icc 0 c) :
    slope c K u * (v - u) ≤ slack c K v - slack c K u := by
  rcases le_total u v with h' | h'
  · obtain ⟨t, ht, he⟩ := mean_value h' (fun t _ => h.hasDerivAt_slack t)
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (h.slope_mono hu ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩ ht.1) (sub_nonneg.mpr h')
  · obtain ⟨t, ht, he⟩ := mean_value h' (fun t _ => h.hasDerivAt_slack t)
    have ht' := mul_le_mul_of_nonneg_right
      (h.slope_mono ⟨hv.1.trans ht.1, ht.2.trans hu.2⟩ hu ht.2) (sub_nonneg.mpr h')
    linarith

/-- Compensation truncated at the reference angle. -/
def Q (c v : ℝ) : ℝ := slack c (Mprice c) (min v c)

def Qslope (c v : ℝ) : ℝ := slope c (Mprice c) (min v c)

theorem Q_zero (hc : c ∈ Ioo 0 (π / 2)) (hv : c ≤ v) : Q c v = 0 := by
  rw [Q, min_eq_right hv, (Mprice_valid hc).slack_self]

theorem Q_nonneg (hc : c ∈ Ioo 0 (π / 2)) (hv : 0 ≤ v) : 0 ≤ Q c v :=
  (Mprice_valid hc).slack_left ⟨le_min hv hc.1.le, min_le_right _ _⟩

theorem Q_anti (hc : c ∈ Ioo 0 (π / 2)) (hu : 0 ≤ u) (huv : u ≤ v) :
    Q c v ≤ Q c u :=
  (Mprice_valid hc).slack_anti ⟨le_min hu hc.1.le, min_le_right _ _⟩
    ⟨le_min (hu.trans huv) hc.1.le, min_le_right _ _⟩ (min_le_min_right _ huv)

theorem Q_tangent (hc : c ∈ Ioo 0 (π / 2)) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Qslope c u * (v - u) ≤ Q c v - Q c u := by
  have h := Mprice_valid hc
  rcases le_total c u with hcu | huc
  · have he : Qslope c u = 0 := by
      rw [Qslope, min_eq_right hcu, slope, add_sub_cancel_right]
      field_simp [h.K_pos.ne']
      ring
    rw [he, zero_mul, Q_zero hc hcu, sub_zero]
    exact Q_nonneg hc hv
  · have ht := h.slack_tangent ⟨hu, huc⟩ ⟨le_min hv hc.1.le, min_le_right v c⟩
    unfold Qslope Q
    rw [min_eq_left huc]
    exact (mul_le_mul_of_nonpos_left (sub_le_sub (min_le_left v c) le_rfl)
      (h.slope_nonpos ⟨hu, huc⟩)).trans ht

theorem large_price (hc : c ∈ Ioo 0 (π / 2)) (hx : 1 ≤ x) (hv : v ∈ Icc 0 (π / 2)) :
    D c x v + Q c v ≤ Mprice c * phi x := by
  have h := Mprice_valid hc
  have hx' : 0 < x := zero_lt_one.trans_le hx
  rcases le_total v c with hvc | hcv
  · rw [Q, min_eq_left hvc]
    exact h.price hx' v
  · rw [Q_zero hc hcv, add_zero]
    have ht := cos_tangent h.mem hv
    have hm := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx)
      (sub_nonpos.mpr (cos_anti hc.1.le hv.2 hcv))
    unfold D
    exact le_trans (b := 0) (by linarith) (mul_nonneg h.K_pos.le (phi_nonneg hx'))

theorem small_angle_price (hc : c ∈ Ioo 0 (π / 2)) (hx : x ≤ 1) (hv : v ∈ Icc 0 c) :
    D c x v + Q c v ≤ 0 := by
  have hp := large_price hc (le_refl 1) (show v ∈ Icc 0 (π / 2) from
    ⟨hv.1, hv.2.trans hc.2.le⟩)
  have ht := mul_nonneg (sub_nonneg.mpr hx)
    (sub_nonneg.mpr (cos_anti hv.1 hc.2.le hv.2))
  simp only [phi, sub_self, Real.log_one, mul_zero] at hp
  unfold D at *
  linarith

/-- For a near-unit ratio the free maximizing angle has nonnegative derivative factor. -/
theorem near_price (hc : c ∈ Ioo 0 (π / 2)) (hx : 0 < x) (hx' : x ≤ 1)
    (hnear : 1 - 19 / 100 * cos c ^ 2 ≤ x ^ 2) (hv : v ∈ Icc 0 (π / 2)) :
    D c x v ≤ Mprice c * phi x := by
  have h := Mprice_valid hc
  have hs := h.sin_pos
  have hsc : sin c ≤ x := le_of_sq_le_sq
    (by nlinarith [sin_sq_add_cos_sq c, sq_nonneg (cos c)]) hx.le
  let w := arcsin (sin c / x)
  have hw : w ∈ Icc 0 (π / 2) :=
    ⟨arcsin_nonneg.mpr (div_pos hs hx).le, arcsin_le_pi_div_two _⟩
  have he : x * sin w = sin c := by
    unfold w
    rw [Real.sin_arcsin
      (by linarith [(div_pos hs hx).le] : -1 ≤ sin c / x) ((div_le_one hx).mpr hsc)]
    field_simp
  have hcw : c ≤ w := by
    by_contra! h'
    have hs' := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hw.1, pi_pos]) hc.2.le h'
    have h0 := sin_nonneg_of_nonneg_of_le_pi hw.1 (by linarith [hw.2, pi_pos])
    nlinarith
  have hwc : 9 / 10 * cos c ≤ x * cos w := by
    have hco := cos_nonneg_of_mem_Icc
      (show w ∈ Icc (-(π / 2)) (π / 2) from ⟨by linarith [hw.1, pi_pos], hw.2⟩)
    apply le_of_sq_le_sq _ (mul_nonneg hx.le hco)
    have hp : (x * cos w) ^ 2 = x ^ 2 - sin c ^ 2 := by
      rw [← he]
      linear_combination x ^ 2 * (sin_sq_add_cos_sq w)
    rw [hp]
    nlinarith [sin_sq_add_cos_sq c]
  have hf : 0 ≤ factor c (Mprice c) w := by
    have hp := mul_le_mul_of_nonneg_left hwc h.K_pos.le
    have he' : Mprice c * (9 / 10 * cos c) = sin c ^ 2 := by
      linear_combination (9 / 10) * Mprice_mul hc
    rw [he'] at hp
    have hh : sin c * sin w ≤ Mprice c * cos w := by
      apply le_of_mul_le_mul_left _ hx
      calc
        x * (sin c * sin w) = sin c * (x * sin w) := by ring
        _ = sin c ^ 2 := by rw [he, sq]
        _ ≤ _ := by linarith
    unfold factor
    nlinarith [h.bound]
  have hp : D c x w ≤ Mprice c * phi x := (le_add_of_nonneg_right (h.slack_right ⟨hcw, hw.2⟩ hf)).trans (h.price hx w)
  have ht := mul_le_mul_of_nonneg_left (cos_tangent hw hv) hx.le
  have he' : x * (-sin w * (v - w)) = -sin c * (v - w) := by
    linear_combination (w - v) * he
  rw [he'] at ht
  unfold D at *
  linarith

end Erdos1045.Perimeter
