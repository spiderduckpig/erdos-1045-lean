module

public import Diameter.Defs
public import Diameter.SecantRectangleCheck
public import Mathlib.Tactic.LinearCombination

/-!
# Lower bounds along the two sides of a layer rectangle
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant.Rectangle

open Cone

def cost (x i e t r z : ℝ) : ℝ :=
  t * phi r + x * (r-1)^2 + (e+2*x)*r*z + (i-x)*r^2*z*(2-z)

variable {A B C L R a r x i e t H : ℝ}

theorem Quadratic.nonneg (h : Quadratic A B C L R) (hl : L ≤ r) (hu : r ≤ R) :
    0 ≤ A*r^2 + B*r + C := by
  rcases h with ⟨ha, hd⟩ | ⟨hp, hq, hd⟩
  · apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 4*A)
    nlinarith only [sq_nonneg (2*A*r+B), hd]
  have h₁ := sub_nonneg.mpr hl
  have h₂ := sub_nonneg.mpr hu
  rcases le_or_gt A 0 with ha | ha
  · rcases (hl.trans hu).eq_or_lt with h | h
    · have he : L = r := le_antisymm hl (hu.trans_eq h.symm)
      rwa [← he]
    · have hh := sub_pos.mpr h
      have hc := neg_nonneg.mpr ha
      apply nonneg_of_mul_nonneg_right _ hh
      rw [show (R-L)*(A*r^2+B*r+C) =
          (R-r)*(A*L^2+B*L+C)+(r-L)*(A*R^2+B*R+C)+(-A)*(r-L)*(R-r)*(R-L) by ring]
      positivity
  rcases hd.resolve_left ha.not_ge with hd | hd
  · rw [show A*r^2+B*r+C = A*L^2+B*L+C + (r-L)*(2*A*L+B) + A*(r-L)^2 by ring]
    positivity
  · have hv := neg_nonneg.mpr hd
    rw [show A*r^2+B*r+C = A*R^2+B*R+C + (R-r)*(-(2*A*R+B)) + A*(R-r)^2 by ring]
    positivity

theorem base_nonneg (ht : 0 ≤ t) (hb : 0 ≤ x + t*weight R)
    (hr : 0 < r) (hu : r ≤ R) : 0 ≤ t*phi r + x*(r-1)^2 := by
  have h := mul_le_mul_of_nonneg_left (bounded hr hu) ht
  linarith only [h, mul_nonneg hb (sq_nonneg (r-1))]

set_option maxHeartbeats 600000 in
theorem Outer.nonneg (h : Outer x i e t R H L a) (ht : 0 ≤ t)
    (hr : 0 < r) (hl : L ≤ r) (hu : r ≤ R) : 0 ≤ cost x i e t r H := by
  have hs := support h.1 hr hu
  have ha := h.1
  rw [show (1-1/a)*(r-a) = (1-1/a)*r - (a-1) by field_simp] at hs
  unfold cost
  linear_combination (norm := (ring_nf; exact le_rfl)) h.2.nonneg hl hu + t * hs

theorem cost_le {x' i' e' t' z : ℝ}
    (hx : x ≤ x') (hi : i ≤ i') (he : e ≤ e') (ht : t ≤ t')
    (hr : 0 < r) (hz : 0 ≤ z) (hu : z ≤ 2) :
    cost x i e t r z ≤ cost x' i' e' t' r z := by
  have hx' := mul_le_mul_of_nonneg_right hx (sq_nonneg (r*(1-z)-1))
  have hi' := mul_le_mul_of_nonneg_right hi
    (mul_nonneg (mul_nonneg (sq_nonneg r) hz) (sub_nonneg.mpr hu))
  have he' := mul_le_mul_of_nonneg_right he (mul_nonneg hr.le hz)
  have ht' := mul_le_mul_of_nonneg_right ht (phi_nonneg hr)
  unfold cost
  linarith only [hx', hi', he', ht']

end Erdos1045.Secant.Rectangle
