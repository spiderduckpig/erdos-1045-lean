module

public import Diameter.SaturationVariation
public import Mathlib.Analysis.Complex.Schwarz
import Diameter.BuildAfterFiltersEnergy

@[expose] public section

noncomputable section

open Filter Topology Metric

namespace Erdos1045.Saturation

/-- Schwarz's lemma in a half-plane, with center `c` and radius `r`. -/
theorem half_plane_schwarz {g : ℂ → ℂ} {c z : ℂ} {r m : ℝ}
    (hm : 0 < m) (hg : Differentiable ℂ g) (h0 : g c = 0)
    (hb : ∀ w ∈ ball c r, (g w).re ≤ m) (hz : z ∈ ball c r) :
    ‖g z‖ ≤ 1 / r * dist z c * ‖2 * (m : ℂ) - g z‖ := by
  let d := fun w => 2 * (m : ℂ) - g w
  have hd (w : ℂ) (hw : w ∈ ball c r) : 0 < ‖d w‖ := by
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
    simp only [d, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith [hb w hw]
  have hn (w : ℂ) (hw : w ∈ ball c r) : ‖g w‖ ≤ ‖d w‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have he : ‖d w‖ ^ 2 - ‖g w‖ ^ 2 = 4 * m * (m - (g w).re) := by
      simp [d, Complex.sq_norm, Complex.normSq_apply]
      ring
    apply sub_nonneg.mp
    rw [he]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hb w hw))
  let f := fun w => g w / d w
  have hf : DifferentiableOn ℂ f (ball c r) :=
    hg.differentiableOn.div (hg.differentiableOn.const_sub _)
      fun w hw => norm_pos_iff.mp (hd w hw)
  have hf0 : f c = 0 := by simp [f, h0]
  have hmap : Set.MapsTo f (ball c r) (closedBall (f c) 1) := by
    intro w hw
    rw [hf0, mem_closedBall, dist_zero_right]
    exact (norm_div _ _).trans_le ((div_le_one (hd w hw)).mpr (hn w hw))
  have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf hmap hz
  rw [hf0, dist_zero_right, show f z = g z / d z from rfl, norm_div] at he
  exact (div_le_iff₀ (hd z hz)).mp he

/-- A quantitative one-sided decrease from a boundary maximum in a tangent disk. -/
theorem tangent_drop {f : ℂ → ℂ} {r t : ℝ} (hf : Differentiable ℂ f)
    (hb : ∀ z ∈ ball (r : ℂ) r, ‖f z‖ ≤ 1) (hc : (f r).re < 1)
    (ht : 0 < t) (htr : t < r) :
    t * (1 - (f r).re) ≤ 4 * r * (1 - (f t).re) := by
  let m := 1 - (f r).re
  let g := fun z => f z - f r
  let D := ‖2 * (m : ℂ) - g t‖
  have hr := ht.trans htr
  have hm : 0 < m := sub_pos.mpr hc
  have hd : dist (t : ℂ) (r : ℂ) = r - t := by
    rw [dist_comm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_of_nonneg (sub_nonneg.mpr htr.le)]
  have htb : (t : ℂ) ∈ ball (r : ℂ) r := mem_ball.mpr (by rw [hd]; linarith)
  have hg (w : ℂ) (hw : w ∈ ball (r : ℂ) r) : (g w).re ≤ m :=
    by
      dsimp only [g, m]
      rw [Complex.sub_re]
      exact sub_le_sub ((Complex.re_le_norm _).trans (hb w hw)) le_rfl
  have he := half_plane_schwarz hm (hf.sub_const (f r)) (sub_self _) hg htb
  rw [hd] at he
  have hD : m ≤ D := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith [hg t htb]
  have hD' : 0 < D := hm.trans_le hD
  have hdif : t * m ≤ r * (D - ‖g t‖) := by
    have hh : r * ‖g t‖ ≤ (r - t) * D := by
      refine (mul_le_mul_of_nonneg_left he hr.le).trans_eq ?_
      dsimp only [D, g]
      field_simp
    linarith [mul_le_mul_of_nonneg_left hD ht.le]
  have hsq : D ^ 2 - ‖g t‖ ^ 2 = 4 * m * (1 - (f t).re) := by
    simp [D, m, g, Complex.sq_norm, Complex.normSq_apply]
    ring
  apply le_of_mul_le_mul_right _ hm
  change t * m * m ≤ _
  calc
    _ ≤ t * m * (D + ‖g t‖) :=
      mul_le_mul_of_nonneg_left (hD.trans (le_add_of_nonneg_right (norm_nonneg _))) (by positivity)
    _ ≤ r * (D - ‖g t‖) * (D + ‖g t‖) :=
      mul_le_mul_of_nonneg_right hdif (by positivity)
    _ = r * (D ^ 2 - ‖g t‖ ^ 2) := by ring
    _ = _ := by rw [hsq]; ring

/-- Strict radial derivative at a disk boundary, written for log modulus.
The entire function has a zero somewhere, ruling out the constant case. -/
theorem tangent_log_deriv_neg {f : ℂ → ℂ} {r d : ℝ} (hf : Differentiable ℂ f)
    (h0 : f 0 ≠ 0) (h1 : f 1 = 0) (hr : 0 < r)
    (hb : ∀ z ∈ ball (r : ℂ) r, ‖f z‖ ≤ ‖f 0‖)
    (hlog : HasDerivAt (fun t : ℝ => Real.log ‖f t‖) d 0) :
    d < 0 := by
  let g := fun w => f w / f 0
  have hg : Differentiable ℂ g := hf.div_const _
  have hg0 : g 0 = 1 := div_self h0
  have hbg (w : ℂ) (hw : w ∈ ball (r : ℂ) r) : ‖g w‖ ≤ 1 :=
    (norm_div _ _).trans_le ((div_le_one (norm_pos_iff.mpr h0)).mpr (hb w hw))
  have hc : (g r).re < 1 := by
    by_contra! h
    have hmax : IsLocalMax (norm ∘ g) (r : ℂ) := by
      filter_upwards [ball_mem_nhds (r : ℂ) hr] with w hw
      exact (hbg w hw).trans (h.trans (Complex.re_le_norm _))
    have heq : g = fun _ => g r :=
      AnalyticOnNhd.eq_of_eventuallyEq (fun x _ => hg.analyticAt x) analyticOnNhd_const
        (Complex.eventually_eq_of_isLocalMax_norm (Eventually.of_forall hg) hmax)
    have he : g 0 = g 1 := (congrFun heq 0).trans (congrFun heq 1).symm
    rw [hg0, show g 1 = 0 from by simp [g, h1]] at he
    exact one_ne_zero he
  have hd : HasDerivAt f (deriv f 0) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact (hf 0).hasDerivAt
  have hx : d = (deriv f 0 / f 0).re := by
    simpa only [Complex.ofReal_zero] using
      hlog.unique (log_norm_deriv hd.comp_ofReal (by simpa using h0))
  have hgd : HasDerivAt (fun t : ℝ => (g t).re) d 0 := by
    rw [hx]
    exact (hd.div_const (f 0)).real_of_complex
  have ha := ((hasDerivAt_id' (0 : ℝ)).mul_const (1 - (g r).re)).sub
    ((hgd.const_sub 1).const_mul (4 * r))
  have hh := deriv_nonpos ha (by
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    simpa only [Pi.sub_apply, Complex.ofReal_zero, hg0, Complex.one_re, sub_self, mul_zero, zero_mul,
      sub_zero, sub_nonpos] using sub_nonpos.mpr (tangent_drop hg hbg hc ht.1 ht.2))
  by_contra! h
  linarith [mul_nonneg hr.le h]

end Erdos1045.Saturation
