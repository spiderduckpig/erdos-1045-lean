module

public import Diameter.PerimeterGreen
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green.Support

open Real Set

variable {f f' f'' : ℝ → ℝ} {l r t C : ℝ}

private theorem tangent_inc (h₀ : ∀ x ∈ Icc l r, HasDerivAt f' (f'' x) x)
    (h₁ : ∀ x ∈ Icc l r, -C ≤ f'' x) {x y : ℝ}
    (hx : l ≤ x) (hy : y ≤ r) (hxy : x ≤ y) : -C * (y-x) ≤ f' y - f' x := by
  obtain ⟨s, hs, he⟩ := Perimeter.mean_value (f' := f'') hxy
    (fun s hs => h₀ s ⟨hx.trans hs.1, hs.2.trans hy⟩)
  exact (mul_le_mul_of_nonneg_right (h₁ s ⟨hx.trans hs.1, hs.2.trans hy⟩)
    (sub_nonneg.mpr hxy)).trans_eq he.symm

/-- A second derivative bounded below gives a global quadratic tangent. -/
theorem tangent_lower (hf : ∀ x ∈ Icc l r, HasDerivAt f (f' x) x)
    (h₀ : ∀ x ∈ Icc l r, HasDerivAt f' (f'' x) x)
    (h₁ : ∀ x ∈ Icc l r, -C ≤ f'' x) {x y : ℝ}
    (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    f x + f' x * (y-x) - C*(y-x)^2/2 ≤ f y := by
  let g := fun t => f t - f' x * (t-x) + C*(t-x)^2/2
  let g' := fun t => f' t - f' x + C*(t-x)
  have hg : ∀ t ∈ Icc l r, HasDerivAt g (g' t) t := by
    intro t ht
    have hi := (hasDerivAt_id' t).sub_const x
    refine (((hf t ht).sub (hi.const_mul (f' x))).add
      (((hi.pow 2).const_mul C).div_const 2)).congr_deriv ?_
    unfold g'
    ring
  suffices h : g x ≤ g y by unfold g at h; linarith only [h]
  rcases le_total x y with hxy | hyx
  · obtain ⟨s, hs, he⟩ := Perimeter.mean_value (f' := g') hxy
      (fun s hs => hg s ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩)
    have hd : 0 ≤ g' s := by
      unfold g'
      linarith only [tangent_inc h₀ h₁ hx.1 (hs.2.trans hy.2) hs.1]
    exact sub_nonneg.mp (he.symm ▸ mul_nonneg hd (sub_nonneg.mpr hxy))
  · obtain ⟨s, hs, he⟩ := Perimeter.mean_value (f' := g') hyx
      (fun s hs => hg s ⟨hy.1.trans hs.1, hs.2.trans hx.2⟩)
    have hd : g' s ≤ 0 := by
      unfold g'
      linarith only [tangent_inc h₀ h₁ (hy.1.trans hs.1) hx.2 hs.2]
    exact sub_nonpos.mp (he.symm ▸ mul_nonpos_of_nonpos_of_nonneg hd (sub_nonneg.mpr hyx))

/-- Endpoint values suffice for an upper bound if their combined slack absorbs curvature. -/
theorem chord_upper (hf : ∀ x ∈ Icc l r, HasDerivAt f (f' x) x)
    (h₀ : ∀ x ∈ Icc l r, HasDerivAt f' (f'' x) x)
    (h₁ : ∀ x ∈ Icc l r, -C ≤ f'' x) {e : ℝ}
    (hl : f l ≤ e) (hr : f r ≤ e) (hgap : C*(r-l)^2/2 ≤ e - f l + (e - f r))
    (ht : t ∈ Icc l r) : f t ≤ e := by
  have hlr := ht.1.trans ht.2
  rcases hlr.eq_or_lt with he | hlt
  · rw [show t = l by linarith [ht.1, ht.2]]
    exact hl
  have hleft := tangent_lower hf h₀ h₁ ht ⟨le_rfl, hlr⟩
  have hright := tangent_lower hf h₀ h₁ ht ⟨hlr, le_rfl⟩
  have htl := sub_nonneg.mpr ht.1
  have htr := sub_nonneg.mpr ht.2
  have hlr' := sub_pos.mpr hlt
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hlr')
  linarith only [mul_le_mul_of_nonneg_left hleft (mul_nonneg htr hlr'.le),
    mul_le_mul_of_nonneg_left hright (mul_nonneg htl hlr'.le),
    mul_le_mul_of_nonneg_left hgap (mul_nonneg htl htr),
    mul_le_mul_of_nonneg_left hl (sq_nonneg (r-t)),
    mul_le_mul_of_nonneg_left hr (sq_nonneg (t-l))]

theorem K_lower (ht : 0 < t) (ht' : t ≤ π / 2) : -2 ≤ 2 * K t := by
  have hs := green_sin_pos ht ht'
  have hc := green_cos_nonneg ht ht'
  have hl := log_le_sub_one_of_pos (by positivity : 0 < 2 * sin t)
  have hu : 1 + log (2 * sin t) ≤ 2 := by linarith only [hl, sin_le_one t]
  unfold K
  linarith only [mul_le_mul_of_nonneg_left hu hc, cos_le_one t,
    mul_nonneg (sub_nonneg.mpr ht') hs.le]

theorem K_upper (ht : 0 < t) (ht' : t ≤ π / 2) : 2 * K t ≤ cos t / sin t ^ 2 := by
  have hs := green_sin_pos ht ht'
  have hc := green_cos_nonneg ht ht'
  have h := Perimeter.cos_tangent (u := t) (v := π/2) ⟨ht.le, ht'⟩
    ⟨by positivity, le_rfl⟩
  rw [cos_pi_div_two] at h
  have hi := log_le_sub_one_of_pos (by positivity : 0 < (2 * sin t)⁻¹)
  rw [log_inv] at hi
  have hu : -log (2*sin t) ≤ 1 / sin t ^ 2 := by
    refine hi.trans (le_trans (sub_le_self _ zero_le_one) ?_)
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sin_le_one t])
  calc
    _ ≤ cos t * (-log (2*sin t)) := by unfold K; linarith only [h]
    _ ≤ cos t * (1 / sin t ^ 2) := mul_le_mul_of_nonneg_left hu hc
    _ = _ := by ring

theorem P''_upper (ht : 0 < t) (ht' : t ≤ π / 2) : P'' t ≤ 9 := by
  unfold P''
  linarith only [neg_one_le_cos (3*t), K_upper ht ht']

theorem P''_lower (ht : 0 < t) (ht' : t ≤ π / 2) {d : ℝ} (hd : 0 < d)
    (h : d ≤ sin t) : -11 - 1/d^2 ≤ P'' t := by
  have hc : cos t / sin t ^ 2 ≤ 1 / d ^ 2 := by
    gcongr
    exact cos_le_one t
  unfold P''
  linarith only [cos_le_one (3*t), K_lower ht ht', hc]

end Erdos1045.Box.Green.Support
