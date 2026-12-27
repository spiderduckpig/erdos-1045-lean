module

public import Diameter.ProjectionConeJ
import Diameter.BuildAfterConvexDirection

/-!
# A scalar criterion for the cone quadratic form
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection

open Spectral

theorem covariance_bound {a c b x y z : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hb : b^2 ≤ a*c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z^2 ≤ x*y) :
    2*b*z ≤ a*x+c*y := by
  have h : (2*b*z)^2 ≤ (a*x+c*y)^2 := by
    linarith only [sq_nonneg (a*x-c*y),
      mul_le_mul hb hz (sq_nonneg z) (mul_nonneg ha hc)]
  exact (le_abs_self _).trans ((sq_le_sq.mp h).trans_eq
    (abs_of_nonneg (add_nonneg (mul_nonneg ha hx) (mul_nonneg hc hy))))

private theorem cone_scalar {p q t v r s k x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z^2 ≤ x*y)
    (ht : 0 ≤ t) (hp : t ≤ p) (hq : t ≤ q)
    (hs : p+q-2*t ≤ 4*s*t) (hv : 0 ≤ v) (hr : v ≤ r*t)
    (ha : 0 ≤ 0.455*(1-r)-0.69*s) (hc : 0 ≤ k-1.145-0.69*s)
    (hb : (0.69*s)^2 ≤ (0.455*(1-r)-0.69*s)*(k-1.145-0.69*s)) :
    let Y := (p+q-2*t)/4
    let W := Y+t-v
    let Z := (p-q)/4
    (1.145*Y-0.455*W)*x + 2*(1.145-0.455)*Z*z + (1.145*W-0.455*Y)*y ≤ k*t*y := by
  dsimp
  have h₁ : |(p-q)/4| ≤ s*t := abs_le.mpr ⟨by linarith only [hs,hp],by linarith only [hs,hq]⟩
  have h₂ := covariance_bound ha hc hb hx hy (show |z|^2 ≤ x*y by rwa [sq_abs])
  have h₃ : (p-q)/4*z ≤ s*t*|z| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  linarith only [h₃, mul_le_mul_of_nonneg_right h₂ ht, mul_le_mul_of_nonneg_right hr hx,
    mul_nonneg hv hy, mul_le_mul_of_nonneg_right hs hx,mul_le_mul_of_nonneg_right hs hy]

variable {n h : ℕ} [NeZero n]

theorem mixed_product (hl : 2 ≤ h) (hu : h+2 ≤ n) :
    b n (h+1) * b n (n-h+1) * (((h:ℝ)-1)*(n-h-1)) =
      g n h ^ 2 * (((h:ℝ)-1)*(n-h-1) + 2*n) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp := u_pos (by omega : 0 < h+1) (by omega : h+1 < n)
  have hq := u_pos (by omega : 0 < h-1) (by omega : h-1 < n)
  rw [b,b,g, ite_eq_left ⟨hl,hu⟩, show n-h+1 = n-(h-1) by omega,
    u_reflect (by omega : h-1 ≤ n), Nat.cast_add, Nat.cast_one,
    Nat.cast_sub (by omega : h-1 ≤ n), Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
  field_simp
  ring

private theorem cone_sum {s : ℝ} (hl : 2 ≤ h) (hu : h+2 ≤ n)
    (hs : (n:ℝ) ≤ 2*s*(((h:ℝ)-1)*(n-h-1))) :
    b n (h+1) + b n (n-h+1) - 2*g n h ≤ 4*s*g n h := by
  have hp := g_le_b hl hu
  have hq := g_le_b (by omega : 2 ≤ n-h) (by omega : n-h+2 ≤ n)
  rw [g_reflect (by omega)] at hq
  have hg := g_pos hl hu
  have hh : 1 < (h:ℝ) := by exact_mod_cast (show 1 < h by omega)
  have hn : (h:ℝ)+1 < n := by exact_mod_cast (show h+1 < n by omega)
  have hd : 0 < ((h:ℝ)-1)*(n-h-1) := mul_pos (by linarith) (by linarith)
  apply le_of_mul_le_mul_left _ (mul_pos hg hd)
  have hm := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)
  linarith only [mixed_product hl hu, mul_nonneg hm hd.le,
    mul_le_mul_of_nonneg_right hs (sq_nonneg (g n h))]

theorem coneQuad_test {x y z s r k : ℝ} (hl : 2 ≤ h) (hu : h+2 ≤ n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z^2 ≤ x*y)
    (hs : (n:ℝ) ≤ 2*s*(((h:ℝ)-1)*(n-h-1))) (hr : 2/(n:ℝ) ≤ r*g n h)
    (ha : 0 ≤ 0.455*(1-r)-0.69*s) (hc : 0 ≤ k-1.145-0.69*s)
    (hb : (0.69*s)^2 ≤ (0.455*(1-r)-0.69*s)*(k-1.145-0.69*s)) :
    coneQuad n h x y z ≤ k * g n h * y := by
  have hq := g_le_b (by omega : 2 ≤ n-h) (by omega : n-h+2 ≤ n)
  rw [g_reflect (by omega)] at hq
  exact cone_scalar hx hy hz (g_nonneg _ _) (g_le_b hl hu) hq (cone_sum hl hu hs)
    (by positivity) hr ha hc hb

end Erdos1045.Projection
