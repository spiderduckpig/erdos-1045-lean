module

public import Diameter.Defs
public import Diameter.SecantRectangleQuad

/-!
# Minimization of the angular term of a layer

For a convex angular quadratic, its possible interior minimum is controlled
by a single radial comparison up to a cut. Beyond that cut the outer angle
is worst. The concave case requires only the two sides.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant.Rectangle

open Cone

variable {x i e t R H L a r z b : ℝ}

private theorem base_angle (hb : 0 ≤ t*phi r+x*(r-1)^2)
    (hr : 0 < r) (hz : 0 ≤ z)
    (hd : 0 ≤ e+2*x+(i-x)*r*(2-z)) : 0 ≤ cost x i e t r z := by
  unfold cost
  linarith only [hb, mul_nonneg (mul_nonneg hr.le hz) hd]

private theorem concave (hx : x ≤ i) (ht : 0 ≤ t) (hb : 0 ≤ x+t*weight R)
    (ho : 0 ≤ e+2*x ∨ Outer x i e t R H 0 a)
    (hr : 0 < r) (hu : r ≤ R) (hz : 0 ≤ z) (hh : z ≤ H) (hH : H ≤ 2) :
    0 ≤ cost x i e t r z := by
  by_cases h : 0 ≤ e+2*x+(i-x)*r*(2-z)
  · exact base_angle (base_nonneg ht hb hr hu) hr hz h
  have hx' := sub_nonneg.mpr hx
  have hz' := sub_nonneg.mpr (hh.trans hH)
  have ha := ho.resolve_left (fun ha ↦ h (add_nonneg ha (by positivity)))
  have h₁ : e+2*x+(i-x)*r*(2-H) ≤ e+2*x+(i-x)*r*(2-z) :=
    add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hh _) (by positivity)) _
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (hz.trans hh)).trans
    (mul_le_mul_of_nonpos_right hh (le_of_not_ge h))
  have h₃ := ha.nonneg ht hr hr.le hu
  unfold cost at *
  linarith only [h₃, mul_le_mul_of_nonneg_left h₂ hr.le]

private theorem increasing (hx : i < x) (ht : 0 ≤ t) (hb : 0 ≤ x+t*weight R)
    (hr : 0 < r) (hu : r ≤ R) (hz : 0 ≤ z)
    (hd : 2*(x-i)*r ≤ e+2*x) : 0 ≤ cost x i e t r z := by
  apply base_angle (base_nonneg ht hb hr hu) hr hz
  have hp := sub_pos.mpr hx
  linarith only [hd, mul_nonneg (mul_nonneg hp.le hr.le) hz]

private theorem transfer (hx : i < x) (hl : 1 < L) (hb : 1 ≤ b)
    (ha : (x+t*weight L)*(L-1)^2 ≥ (x-i)*(L-b)^2)
    (hr : b ≤ r) (hu : r ≤ L) :
    (x-i)*(r-b)^2 ≤ (x+t*weight L)*(r-1)^2 := by
  have h₀ : 0 ≤ (r-b)*(L-1) := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl.le)
  have h₁ : (r-b)*(L-1) ≤ (L-b)*(r-1) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hb)]
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ 2) (sub_nonneg.mpr hx.le)
  apply le_of_mul_le_mul_right _ (pow_pos (sub_pos.mpr hl) 2)
  linarith only [h₂, mul_le_mul_of_nonneg_right ha (sq_nonneg (r-1))]

private theorem inner (hx : i < x) (ht : 0 ≤ t) (hl : 1 < L) (hb : 1 ≤ b)
    (he : 2*(x-i)*b = e+2*x)
    (ha : (x+t*weight L)*(L-1)^2 ≥ (x-i)*(L-b)^2)
    (hr : 0 < r) (hbr : b ≤ r) (hu : r ≤ L) : 0 ≤ cost x i e t r z := by
  have hh := transfer hx hl hb ha hbr hu
  have hs := mul_nonneg (sub_nonneg.mpr hx.le) (sq_nonneg (r*z-(r-b)))
  unfold cost
  rw [← he]
  linarith only [hh, hs, mul_le_mul_of_nonneg_left (bounded hr hu) ht]

private theorem beyond (hx : i < x) (hr : 0 < r) (hb : b ≤ r*(1-H))
    (he : 2*(x-i)*b = e+2*x) (hh : z ≤ H) :
    cost x i e t r H ≤ cost x i e t r z := by
  have h₁ := sub_nonneg.mpr hx.le
  have h₂ := sub_nonneg.mpr hh
  have h₃ := sub_nonneg.mpr hb
  have hp : 0 ≤ (x-i)*r*(H-z)*(2*(r*(1-H)-b)+r*(H-z)) := by positivity
  unfold cost
  rw [← he]
  linarith only [hp]

private theorem convex (hx : i < x) (ht : 0 ≤ t) (hc : 0 ≤ x+t*weight R)
    (he : 2*(x-i)*b = e+2*x) (hb : 1 ≤ b) (hl : 1 < L)
    (ha : (x+t*weight L)*(L-1)^2 ≥ (x-i)*(L-b)^2)
    (ho : R ≤ L ∨ (b ≤ L*(1-H) ∧ Outer x i e t R H L a))
    (hr : 0 < r) (hu : r ≤ R) (hz : 0 ≤ z) (hh : z ≤ H) :
    0 ≤ cost x i e t r z := by
  have hxp := sub_pos.mpr hx
  rcases le_total r b with h | h
  · exact increasing hx ht hc hr hu hz ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq he)
  rcases le_or_gt r L with h₁ | h₁
  · exact inner hx ht hl hb he ha hr h h₁
  obtain ⟨hv, hp⟩ := ho.resolve_left (not_le.mpr (h₁.trans_le hu))
  have ht₁ := pos_of_mul_pos_right ((zero_lt_one.trans_le hb).trans_le hv)
    (zero_lt_one.trans hl).le
  exact (hp.nonneg ht hr h₁.le hu).trans
    (beyond hx hr (hv.trans (mul_le_mul_of_nonneg_right h₁.le ht₁.le)) he hh)

theorem Test.nonneg (h : Test x i e t R H L a)
    (hr : 0 < r) (hu : r ≤ R) (hz : 0 ≤ z) (hh : z ≤ H) :
    0 ≤ cost x i e t r z := by
  obtain ⟨hH, ht, hb, ⟨hx, ho⟩ | ⟨hx, ho⟩⟩ := h
  · exact concave hx ht hb ho hr hu hz hh hH
  have hp := sub_pos.mpr hx
  rcases ho with h | ⟨h₁, _, h₂, ha, hv⟩
  · exact increasing hx ht hb hr hu hz ((mul_le_mul_of_nonneg_left hu (by positivity)).trans h)
  exact convex hx ht hb (mul_div_cancel₀ _ (by positivity)) h₁ h₂ ha hv hr hu hz hh

end Erdos1045.Secant.Rectangle
