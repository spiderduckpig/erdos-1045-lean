module

public import Diameter.Defs
public import Diameter.FrozenSpeedRMS

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real
open Tail (mean mean_le mean_add mean_mul J)

variable {n : ℕ} [NeZero n] {q d g H p : Fin n → ℝ}

theorem accel_rms (hn : 128 ≤ n)
    (hg : RMS g (4 * 5.657 / (2 * (n:ℝ)^2 * √(n:ℝ))))
    (hs : ∀ i, |H i| ≤ 4.3 * kappa n / n)
    (hp : RMS p (0.955 * √(n:ℝ))) (hp' : ∀ i, |p i| ≤ 0.658 * n)
    (ht : RMS (fun i => smallBound (eps n) (d i) (H i) (p i)) 0.0015)
    (h : ∀ i, |q i| ≤ accelBound n (eps n) (g i) (d i) (H i) (p i) (J n q i)) :
    RMS q 1.10 := by
  let Q := √(mean (fun i => q i ^ 2))
  have hq : RMS q Q := RMS.exact q
  have a := rates hn
  have he := a.ep
  have hk : 0 ≤ kappa n := by linarith only [kappa_one a.big]
  have h₁ := (hg.abs_list.smul (show 0 ≤ 1.00002 / eps n by positivity)).mono a.accel
  have hh : ∀ i, |(|H i|)| ≤ 4.3 * kappa n / n := by simpa using hs
  have h₂ := ((hp.abs_list.mul (by positivity) hh).smul
    (by norm_num : (0:ℝ) ≤ 2.02)).mono a.mixed
  have h₃ := ((hp.square (by positivity) hp').smul
    (show 0 ≤ 0.501 * eps n by positivity)).mono a.radial
  have h₄ := (Tail.J_rms (by omega) hq).abs_list.smul
    (show 0 ≤ 54 * kappa n / (n : ℝ)^2 by positivity)
  have h₅ := (((((h₁.add ht).add h₂).add h₃).add h₄).major h).lower hq.pos
    (sq_sqrt (by unfold mean; positivity)).le
  apply hq.mono
  linarith only [h₅, mul_le_mul_of_nonneg_right a.feedback hq.pos]

theorem accel_mean (hn : 128 ≤ n)
    (hg : mean (fun i => |g i|) ≤ 32 / (2 * (n:ℝ)^3))
    (hh : RMS H (1.01 / n)) (hp : RMS p (0.955 * √(n:ℝ)))
    (ht : RMS (fun i => smallBound (eps n) (d i) (H i) (p i)) 0.0015)
    (hq : RMS q 1.10)
    (h : ∀ i, |q i| ≤ accelBound n (eps n) (g i) (d i) (H i) (p i) (J n q i)) :
    mean (fun i => |q i|) ≤ 0.225 := by
  have a := rates hn
  have he := a.ep
  have hk : 0 ≤ kappa n := by linarith only [kappa_one a.big]
  have h₁ := (mul_le_mul_of_nonneg_left hg
    (show 0 ≤ 1.00002 / eps n by positivity)).trans a.accel_mean
  have h₂ := (mul_le_mul_of_nonneg_left (hh.abs_list.cauchy hp.abs_list)
    (by norm_num : (0:ℝ) ≤ 2.02)).trans a.mixed_mean
  have h₃ := (mul_le_mul_of_nonneg_left hp.sq
    (show 0 ≤ 0.501 * eps n by positivity)).trans a.radial_mean
  have h₄ := mul_le_mul_of_nonneg_left (Tail.J_rms (by omega) hq).abs_list.average
    (show 0 ≤ 54 * kappa n / (n : ℝ)^2 by positivity)
  refine (mean_le h).trans ?_
  simp only [accelBound, mean_add, mean_mul]
  linarith only [h₁, h₂, h₃, h₄, ht.average, a.feedback]

end Erdos1045.Frozen
