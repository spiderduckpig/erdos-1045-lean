module

public import Diameter.Defs
public import Diameter.FrozenPartial
import Diameter.BuildAfterStationaryValue

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real Box.Chart

namespace Rates

variable {n e D h r σ d g H p y q : ℝ} (a : Rates n e)
include a

theorem second_partial (hd : Domain n D h r) (hs : |σ| = 1) (hd₁ : |d| ≤ 13.1 / n ^ 2)
    (he : e * q = σ * (GD D h r * g + Gr D h r * (σ * e * y) +
      GDD D h r * d ^ 2 + 2 * GDh D h r * d * H +
      2 * GDr D h r * d * (σ * e * p) + Ghh D h r * H ^ 2 +
      2 * Ghr D h r * H * (σ * e * p) + Grr D h r * (σ * e * p) ^ 2)) :
    |q| ≤ accelBound n e g d H p y := by
  have hh : |Ghh D h r| ≤ 3.19 * e := by
    refine hd.Ghh_le.trans ?_
    rw [div_le_iff₀ (pow_pos a.pos _)]
    linarith only [a.lower, a.ep, mul_pos (pow_pos a.pos 2) a.ep]
  have hc : |2 * Ghr D h r * H| ≤ 2.02 * |H| := by
    apply abs_factor
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hd.Ghr_le]
  have ht₁ := abs_both (abs_factor hd.GD_le g) (abs_factor hd.Gr_le (σ * e * y))
  have ht₂ := abs_both (abs_both ht₁ (a.scalar_sq hd.GDD_le hd₁))
    (a.scalar_mixed hd.GDh_le hd₁ H)
  have ht₃ := abs_both (abs_both ht₂ (a.scalar_mixed hd.GDr_le hd₁ (σ * e * p)))
    (abs_factor hh (H ^ 2))
  have ht₄ := abs_both (abs_both ht₃ (abs_factor hc (σ * e * p)))
    (abs_factor hd.Grr_le ((σ * e * p) ^ 2))
  apply le_of_mul_le_mul_left _ a.ep
  rw [← abs_of_pos a.ep, ← abs_mul, abs_of_pos a.ep, he, abs_mul, hs, one_mul]
  refine ht₄.trans_eq ?_
  simp only [abs_pow, abs_mul, hs, abs_of_pos a.ep, one_mul, sq_abs, accelBound, smallBound]
  have hc₁ : e * (1.00002 / e) = 1.00002 := mul_div_cancel₀ _ a.ep.ne'
  have hc₂ : |p| ^ 2 = p ^ 2 := sq_abs _
  linarith only [congrArg (fun x => x * |g|) hc₁,
    congrArg (fun x => 0.501 * e ^ 2 * x) hc₂]

end Rates

end Erdos1045.Frozen
