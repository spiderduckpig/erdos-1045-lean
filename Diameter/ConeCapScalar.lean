module

public import Diameter.ConeCapTrig

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.Caps

open Real

def productLo (l r b : ℝ) :=
  min (cosLo b * ((1-2*r) * wLo₂ r)) (cosLo b * ((1-2*l) * 1.0005))

def varHi (l r u v b p : ℝ) :=
  (1-l) * (1/2 + capE l v p ^ 2) - productLo l r b / 2 -
    2 * sinLo b * capE r u p * (1-2*r) * wLo r - l * wLo r ^ 2 * sinLo b ^ 2

def maxHi (l r v b p : ℝ) :=
  max ((1-l) * max 0 (3.142*r - sinLo b + capE l v p)) r + r * 1.0002 * b

structure Box (s x w w₂ b p l r u v : ℝ) : Prop where
  l₀ : 0 ≤ l
  sl : l ≤ s
  sr : s ≤ r
  r₁ : r ≤ 1/2
  u₀ : 0 ≤ u
  xu : u ≤ x
  xv : x ≤ v
  wl : wLo r ≤ w
  wh : w ≤ 1.0002
  w₂l : wLo₂ r ≤ w₂
  w₂h : w₂ ≤ 1.0005
  b₀ : 0 ≤ b
  b₁ : b ≤ 1
  p₀ : 0 < p

variable {s x w w₂ b p l r u v : ℝ}

theorem Box.first (h : Box s x w w₂ b p l r u v) :
    0 ≤ capE r u p ∧ capE r u p ≤ capE s x p ∧ capE s x p ≤ capE l v p := by
  have hp := h.p₀
  have h₁ := h.sl
  have h₂ := h.sr
  have h₃ : 0 ≤ 1 - 2*r := by linarith [h.r₁]
  have h₄ : 0 ≤ 1 - 2*s := by linarith
  have hx := h.u₀.trans h.xu
  have hu := h.u₀
  have hv := hx.trans h.xv
  unfold capE
  refine ⟨by positivity, ?_, ?_⟩
  · gcongr
    linarith only [h.xu, h.sr]
  · gcongr
    linarith only [h.xv, h.sl]

theorem Box.product (h : Box s x w w₂ b p l r u v) :
    productLo l r b ≤ cos (2*b) * (1-2*s) * w₂ := by
  have hw : 0 ≤ w₂ := (le_max_left _ _).trans h.w₂l
  have hw' : 0 ≤ wLo₂ r := le_max_left _ _
  have hs : 0 ≤ 1 - 2*s := by linarith [h.sr, h.r₁]
  have hr : 0 ≤ 1 - 2*r := by linarith [h.r₁]
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cosLo_le h.b₀ h.b₁) (mul_nonneg hs hw))
  rcases le_total 0 (cosLo b) with hc|hc
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (by linarith [h.sr]) h.w₂l hw' hs) hc)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left
      (mul_le_mul (by linarith [h.sl]) h.w₂h hw (by linarith [h.sl])) hc)

theorem Box.variance (h : Box s x w w₂ b p l r u v) :
    capV s x w w₂ b p ≤ varHi l r u v b p := by
  have hl := h.l₀
  have hs := hl.trans h.sl
  have hs' : 0 ≤ 1 - s := by linarith [h.sr, h.r₁]
  have hl' : 0 ≤ 1 - l := by linarith [h.sl]
  have hr : 0 ≤ 1 - 2*r := by linarith [h.r₁]
  have hr' : 0 ≤ 1 - 2*s := by linarith [h.sr]
  have hw : 0 ≤ wLo r := le_trans (by norm_num : (0:ℝ) ≤ 0.636) (le_max_left _ _)
  have hw' := hw.trans h.wl
  have hb := sinLo_nonneg h.b₀ h.b₁
  have hb' : sinLo b ≤ sin b := sin_ge_sub_cube h.b₀
  have hb'' := hb.trans hb'
  obtain ⟨he,he₁,he₂⟩ := h.first
  have he' := he.trans he₁
  have he'' := he'.trans he₂
  unfold capV varHi
  refine sub_le_sub (sub_le_sub (sub_le_sub ?_ (div_le_div_of_nonneg_right h.product (by norm_num)))
    ?_) ?_
  · gcongr
    exact h.sl
  · gcongr <;> first | exact h.sr | exact h.wl
  · gcongr <;> first | exact h.sl | exact h.wl

theorem Box.maximum (h : Box s x w w₂ b p l r u v) :
    capG s x w b p ≤ maxHi l r v b p := by
  have hs := h.l₀.trans h.sl
  have hs' : 0 ≤ 1-s := by linarith only [h.sr, h.r₁]
  have hr := hs.trans h.sr
  have hb := h.b₀
  have hw : 0 ≤ w := le_trans (le_trans (by norm_num : (0:ℝ) ≤ 0.636) (le_max_left _ _)) h.wl
  have hy : sin (π*s-b) + capE s x p ≤ max 0 (3.142*r - sinLo b + capE l v p) :=
    le_trans (add_le_add (sin_shift hs h.sr hb) h.first.2.2) (le_max_right _ _)
  unfold capG maxHi
  apply add_le_add
  · exact max_le_max ((mul_le_mul_of_nonneg_left hy hs').trans
      (mul_le_mul_of_nonneg_right (by linarith [h.sl]) (le_max_left _ _))) h.sr
  · exact (mul_le_mul_of_nonneg_left (sin_le hb) (mul_nonneg hs hw)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul h.sr h.wh hw hr) hb)

variable {H U D : ℝ}

theorem Box.sufficient (h : Box s x w w₂ b p l r u v)
    (hH : 0 ≤ H) (hU : 0 ≤ U) (hD : 0 ≤ D)
    (hsq : 2 * U * varHi l r u v b p ≤ D ^ 2)
    (hm : v * (H / 128 / p + p * 0.5002 * (1-l) + D) +
        U * v ^ 2 * maxHi l r v b p < wLo r * sinLo b) :
    capLHS s x w w₂ H U b p < w * sin b := by
  have hw : 0 ≤ wLo r := le_trans (by norm_num : (0:ℝ) ≤ 0.636) (le_max_left _ _)
  have hw' := hw.trans h.wl
  have hb := sinLo_nonneg h.b₀ h.b₁
  have hb' : sinLo b ≤ sin b := sin_ge_sub_cube h.b₀
  have hr := (h.l₀.trans h.sl).trans h.sr
  have hb₀ := h.b₀
  have hx := h.u₀.trans h.xu
  have hv := hx.trans h.xv
  have hl : 0 ≤ 1-l := by linarith only [h.sl, h.sr, h.r₁]
  have hp := h.p₀
  have hsqrt : √(2 * U * capV s x w w₂ b p) ≤ D :=
    (sqrt_le_left hD).mpr ((mul_le_mul_of_nonneg_left h.variance (by positivity)).trans hsq)
  have hm' : 0 ≤ maxHi l r v b p :=
    add_nonneg (hr.trans (le_max_right _ _)) (by positivity)
  refine lt_of_le_of_lt ?_ (hm.trans_le (mul_le_mul h.wl hb' hb hw'))
  unfold capLHS
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_) hsqrt) hx).trans
      (mul_le_mul_of_nonneg_right h.xv (by positivity))
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left h.sl _) (by positivity)
  · exact (mul_le_mul_of_nonneg_left h.maximum (by positivity : 0 ≤ U * x^2)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h.xv _) hU) hm')

end Erdos1045.Cone.Caps
