module

public import Diameter.SmallFour
import Diameter.BuildAfterMatrixRoot72

@[expose] public section

noncomputable section

namespace Erdos1045.Small

/-- Three-variable arithmetic-geometric mean inequality in cubic form. -/
theorem amgm3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a*b*c ≤ ((a+b+c)/3)^3 := by
  have h : 0 ≤ (a+b-2*c)^2 * (4*(a+b)+c) + 27*c*(a-b)^2 := by positivity
  linarith

/-- The fourth site has this exact relation to the three unit-separated sites.
The product of the three radial slacks is the defect from the boundary. -/
theorem triangle_identity {x y z : ℝ} (hg : gram 1 1 x 1 y z = 0) :
    (2-(x+y+z))^2 = 3*x*y*z + 3*(1-x)*(1-y)*(1-z) := by
  unfold gram at hg
  linear_combination -hg

theorem triangle_sum {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx' : x ≤ 1) (hy' : y ≤ 1) (hz' : z ≤ 1)
    (hg : gram 1 1 x 1 y z = 0) :
    x+y+z ≤ 2 - Real.sqrt 3 * Real.sqrt (x*y*z) := by
  have hp := mul_nonneg (mul_nonneg hx hy) hz
  have hle : 3 * (x*y*z) ≤ (2-(x+y+z))^2 := by
    rw [triangle_identity hg]
    have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy'))
      (sub_nonneg.mpr hz')
    linarith
  have hs : 0 ≤ 2-(x+y+z) := by
    by_contra hn
    have h : 0 < x+y+z-2 := by linarith
    have hxy : x+y+z-2 ≤ x*y := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')]
    have hzz : x+y+z-2 ≤ z := by linarith
    nlinarith [mul_le_mul hxy hzz h.le (mul_nonneg hx hy), sq_pos_of_pos h]
  apply le_sub_comm.mpr
  apply le_of_sq_le_sq _ hs
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sq_sqrt hp]
  exact hle

/-- The sum of the cross distances squared exceeds the sum of the two internal
squared-distance sums by the squared norm of the difference of the two sums. -/
theorem two_triples (a b c e f g : ℂ) :
    d a b + d a c + d b c + (d e f + d e g + d f g) ≤
      (d a e + d b e + d c e) + (d a f + d b f + d c f) + (d a g + d b g + d c g) := by
  have h := d_nonneg (a+b+c) (e+f+g)
  simp only [d_coord, Complex.add_re, Complex.add_im] at h ⊢
  linarith

theorem root_three_t : 1 - Real.sqrt 3 * t = 2*t := by
  unfold t
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

/-- The product of distances to an equilateral triple. -/
def radial (a b c x : ℂ) : ℝ := Real.sqrt (d a x * d b x * d c x)

theorem radial_nonneg (a b c x : ℂ) : 0 ≤ radial a b c x := Real.sqrt_nonneg _

theorem radial_sq (a b c x : ℂ) : radial a b c x ^ 2 = d a x * d b x * d c x :=
  Real.sq_sqrt (mul_nonneg (mul_nonneg (d_nonneg _ _) (d_nonneg _ _)) (d_nonneg _ _))

theorem radial_bound {n : ℕ} {z : Fin n → ℂ} (hf : Feasible z) {a b c : Fin n}
    (hab : d (z a) (z b) = 1) (hac : d (z a) (z c) = 1) (hbc : d (z b) (z c) = 1)
    (i : Fin n) : radial (z a) (z b) (z c) (z i) ≤ t := by
  let w := fun j : Fin 4 => z (![a,b,c,i] j)
  have hfw : Feasible w := fun j k => hf _ _
  have hle := (Δ_le_M hfw).trans four_upper
  rw [delta_four] at hle
  change 4096 * (d (z a) (z b) * d (z a) (z c) * d (z a) (z i) *
    d (z b) (z c) * d (z b) (z i) * d (z c) (z i)) ≤ _ at hle
  simp only [hab, hac, hbc, one_mul, mul_one] at hle
  apply Real.sqrt_le_iff.mpr
  exact ⟨t_pos.le, by linarith⟩

theorem radial_sum {n : ℕ} {z : Fin n → ℂ} (hf : Feasible z) {a b c : Fin n}
    (hab : d (z a) (z b) = 1) (hac : d (z a) (z c) = 1) (hbc : d (z b) (z c) = 1)
    (i : Fin n) : d (z a) (z i) + d (z b) (z i) + d (z c) (z i) ≤
        2 - Real.sqrt 3 * radial (z a) (z b) (z c) (z i) := by
  have hg := gram_zero (z a) (z b) (z c) (z i)
  rw [hab,hac,hbc] at hg
  exact triangle_sum (d_nonneg _ _) (d_nonneg _ _) (d_nonneg _ _)
    (d_le hf _ _) (d_le hf _ _) (d_le hf _ _) hg

theorem radial_mono {p : ℝ} (hp : 0 ≤ p) (hpt : p ≤ t) :
    p^2 * (1 - Real.sqrt 3 * p) ≤ t^2 * (2*t) := by
  have ht := t_pos
  have ht4 : 1/4 < t := by nlinarith [t_rel, sq_pos_of_pos ht]
  have hs : 0 ≤ 1 - Real.sqrt 3 * (t+p) := by
    linarith [root_three_t, mul_le_mul_of_nonneg_left hpt (Real.sqrt_nonneg 3)]
  rw [← root_three_t]
  have h : 0 ≤ (t-p) * ((t+p) * (1 - Real.sqrt 3 * (t+p)) + Real.sqrt 3 * t * p) :=
    mul_nonneg (sub_nonneg.mpr hpt)
      (add_nonneg (mul_nonneg (by linarith) hs) (by positivity))
  linarith

/-- Scalar optimization for an arbitrary second triple. -/
theorem two_triples_bound {p q r x y z : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hp' : p ≤ t) (hq' : q ≤ t) (hr' : r ≤ t)
    (hs : x+y+z ≤ 3 - Real.sqrt 3*(p+q+r)) :
    (p*q*r)^2 * (x*y*z) ≤ 8*t^9 := by
  let m := (p+q+r)/3
  have hm : 0 ≤ m := by unfold m; positivity
  have hmt : m ≤ t := by unfold m; linarith
  have hxyz : (x+y+z)/3 ≤ 1 - Real.sqrt 3 * m := by unfold m; linarith
  have hnm : 0 ≤ 1 - Real.sqrt 3 * m := le_trans (by positivity) hxyz
  calc
    (p*q*r)^2 * (x*y*z) ≤ (m^3)^2 * (1 - Real.sqrt 3 * m)^3 := by
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) (amgm3 hp hq hr) 2)
        ((amgm3 hx hy hz).trans (pow_le_pow_left₀ (by positivity) hxyz 3))
        (by positivity) (by positivity)
    _ = (m^2 * (1 - Real.sqrt 3 * m))^3 := by ring
    _ ≤ (t^2 * (2*t))^3 := pow_le_pow_left₀ (by positivity) (radial_mono hm hmt) 3
    _ = 8*t^9 := by ring

/-- Sharp six-point bound whenever the first three sites form a diameter triangle.
No contact or boundary-order assumption is needed on the other three sites. -/
theorem delta_six_triangle {z : Fin 6 → ℂ} (hf : Feasible z)
    (h01 : d (z 0) (z 1) = 1) (h02 : d (z 0) (z 2) = 1) (h12 : d (z 1) (z 2) = 1) :
    Δ z ≤ 2^33 * t^9 := by
  have h := two_triples (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)
  rw [h01,h02,h12] at h
  have hsum := radial_sum hf h01 h02 h12
  have hb := radial_bound hf h01 h02 h12
  have hu := two_triples_bound (radial_nonneg _ _ _ _) (radial_nonneg _ _ _ _)
    (radial_nonneg _ _ _ _) (d_nonneg (z 3) (z 4)) (d_nonneg (z 3) (z 5))
    (d_nonneg (z 4) (z 5)) (hb 3) (hb 4) (hb 5) (by linarith [hsum 3, hsum 4, hsum 5])
  rw [mul_pow, mul_pow, radial_sq, radial_sq, radial_sq] at hu
  rw [delta_six, h01, h02, h12]
  linear_combination 2^30 * hu

theorem delta_six_triangle_perm {z : Fin 6 → ℂ} (hf : Feasible z) (σ : Equiv.Perm (Fin 6))
    (h01 : ‖z (σ 0) - z (σ 1)‖ = 2) (h02 : ‖z (σ 0) - z (σ 2)‖ = 2)
    (h12 : ‖z (σ 1) - z (σ 2)‖ = 2) : Δ z ≤ 2^33 * t^9 := by
  rw [← Δ_comp_perm z σ]
  exact delta_six_triangle (hf.comp_perm σ) ((d_one_iff _ _).2 h01)
    ((d_one_iff _ _).2 h02) ((d_one_iff _ _).2 h12)

end Erdos1045.Small
