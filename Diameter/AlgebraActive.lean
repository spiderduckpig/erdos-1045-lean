module

public import Diameter.AlgebraGreenShape

/-!
# Inactive branches near the singular endpoint

On the first arc K is decreasing. Up to 0.12 its derivative is at
most −3, so P(t)−sin(3t) is increasing. Three point evaluations
therefore control all of the short initial intervals.
-/

@[expose] public section

namespace Erdos1045.Box.Green

open Real

variable {t : ℝ}

namespace Endpoint

set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

theorem K_051 : 0.67 < K 0.051 := by
  have hx : (QI.point (51/1000)).Holds 0.051 := by norm_num [QI.point, QI.Holds]
  have h := Endpoint.lower (QI.point (51/1000))
    ⟨-229/100, -228/100⟩ (67/100) hx (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem K_075 : 1/2 < K 0.075 := by
  have hx : (QI.point (75/1000)).Holds 0.075 := by norm_num [QI.point, QI.Holds]
  have h := Endpoint.lower (QI.point (75/1000))
    ⟨-1898060/10^6, -1898055/10^6⟩ (1/2) hx (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem K_120 : 0.3 < K 0.12 := by
  have hx : (QI.point (120/1000)).Holds 0.12 := by norm_num [QI.point, QI.Holds]
  have h := Endpoint.lower (QI.point (120/1000))
    ⟨-1429520/10^6, -1429515/10^6⟩ (3/10) hx (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem K_103 : -0.1644 < K 1.03 := by
  have hx : (QI.point (1030/1000)).Holds 1.03 := by norm_num [QI.point, QI.Holds]
  have h := Endpoint.lower (QI.point (1030/1000))
    ⟨539176/10^6, 539181/10^6⟩ (-1644/10000) hx (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem sin_cos_36 : cos (3 * 0.12) < 0.94 ∧ 0.35 < sin (3 * 0.12) := by
  have hx : (QI.point (36/100)).Holds (3 * 0.12) := by norm_num [QI.point, QI.Holds]
  have hc := (hx.cos 14).lt_of_hi_lt_lo (QI.holds_point (94/100)) (by decide +kernel)
  have hs := (QI.holds_point (35/100)).lt_of_hi_lt_lo (hx.sin 14) (by decide +kernel)
  norm_num at hc hs ⊢
  exact ⟨hc, hs⟩

end Endpoint

open Endpoint (K_051 K_075 K_120 sin_cos_36)

theorem K'_small (ht : 0 < t) (hu : t ≤ 0.12) : K' t ≤ -3 := by
  have hu' : t ≤ π / 2 := by linarith [pi_gt_three]
  have hs := green_sin_pos ht hu'
  have hsu : sin t ≤ 0.12 := (sin_le ht.le).trans hu
  have hlog := mul_nonpos_of_nonneg_of_nonpos hs.le
    (log_nonpos (show 0 ≤ 2 * sin t by positivity) (by linarith))
  have hd : 8 ≤ cos t ^ 2 / sin t := by
    rw [le_div_iff₀ hs]
    nlinarith [sin_sq_add_cos_sq t]
  have hm : (π/2 - t)*cos t ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left (cos_le_one t) (sub_nonneg.mpr hu')
    linarith [pi_lt_four]
  unfold K'
  linarith

theorem inactive_monotone :
    MonotoneOn (fun t => P t - sin (3*t)) (Set.Ioc 0 0.12) := by
  have hd (x : ℝ) (hx : x ∈ Set.Ioc 0 (0.12 : ℝ)) :
      HasDerivAt (fun t => P t - sin (3*t)) (P' x - cos (3*x)*3) x := by
    exact (hasDerivAt_P hx.1 (by linarith [hx.2, pi_gt_three])).sub
      (by simpa only [mul_one] using ((hasDerivAt_id' x).const_mul 3).sin)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => P' x - cos (3*x)*3)
    (convex_Ioc _ _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have h : x ∈ Set.Ioc 0 (0.12 : ℝ) := interior_subset hx
  unfold P'
  linarith [K'_small h.1 h.2, sin_le_one (3*x), cos_le_one (3*x)]

theorem inactive_zero (ht : 0 < t) (ht' : t ≤ 0.075) : P t < 0 := by
  have hh : 0.075 ≤ π/12 := by linarith [pi_gt_three]
  have hk := K_near_antitone ⟨ht, ht'.trans hh⟩ ⟨by norm_num, hh⟩ ht'
  unfold P
  linarith [K_075, cos_le_one (3*t)]

theorem inactive_one (ht : 0 < t) (ht' : t ≤ 0.12) : P t < |sin (3*t)| := by
  have hm := inactive_monotone ⟨ht, ht'⟩ ⟨by norm_num, le_rfl⟩ ht'
  change P t - sin (3*t) ≤ P 0.12 - sin (3*0.12) at hm
  have hu : P 0.12 - sin (3*0.12) < 0 := by
    unfold P
    linarith [K_120, sin_cos_36.1, sin_cos_36.2]
  exact (sub_neg.mp (hm.trans_lt hu)).trans_le (le_abs_self _)

theorem inactive_small (ht : 0 < t) (ht' : t ≤ 0.051) :
    P t + |sin (3*t)| ≤ 0 := by
  have hh : 0.051 ≤ π/12 := by linarith [pi_gt_three]
  have hk := K_near_antitone ⟨ht, ht'.trans hh⟩ ⟨by norm_num, hh⟩ ht'
  have hs : |sin (3*t)| ≤ |3*t| := abs_sin_le_abs
  rw [abs_of_pos (by positivity : 0 < 3*t)] at hs
  unfold P
  linarith [K_051, cos_le_one (3*t)]

end Erdos1045.Box.Green
