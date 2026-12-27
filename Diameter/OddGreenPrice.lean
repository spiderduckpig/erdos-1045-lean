module

public import Diameter.Defs
public import Diameter.OddGreenDiagonal
public import Diameter.BoxSupport
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green

open Real

variable {m : ℕ}

/-- Normalized cost of the sign-flip tolerance. -/
theorem diagonal_price (hm : 64 ≤ m) :
    27 / (4 * ((2*m:ℕ):ℝ) * amplitude (2*m) * rho m * scale m) ≤ 0.684 * b m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ha := amplitude_lower (n := 2*m) (by omega)
  have ha' := amplitude_pos (n := 2*m) (by omega)
  have hr := rho_ge_one hm
  have hs := scale_ge_one hm
  have hr' := zero_lt_one.trans_le hr
  have hs' := zero_lt_one.trans_le hs
  have hb : 0 < b m := div_pos pi_pos hm'
  rw [div_le_iff₀ (by positivity)]
  calc
    (27:ℝ) ≤ 0.684 * 4 * π^2 := by
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.1415) pi_gt_d4.le 2]
    _ = 0.684 * b m * (4 * ((2*m:ℕ):ℝ) * (π/2) * 1 * 1) := by
      unfold b
      push_cast
      field_simp
    _ ≤ _ := by gcongr

/-- On the zero cell the kernel term cancels the threshold exactly. -/
theorem diagonal_identity (hm : 64 ≤ m) (q : ℝ) :
    (2 * (amplitude (2*m) / ((2*m:ℕ):ℝ)) * |residual m (scale m) q 0| -
      zeta m 27) / (rho m * scale m) =
    -b m / 2 + 27 / (4 * ((2*m:ℕ):ℝ) * amplitude (2*m) * rho m * scale m) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ha := amplitude_pos (n := 2*m) (by omega)
  have hr := zero_lt_one.trans_le (rho_ge_one hm)
  have hs := zero_lt_one.trans_le (scale_ge_one hm)
  have he : residual m (scale m) q 0 = scale m - 2 * kernel (2*m) 0 := by
    simp [residual, wave]
  rw [he, abs_of_nonpos (sub_nonpos.mpr (diagonal_ge hm)), zeta]
  have ha' : amplitude (2*m) = rho m * (π/2) := by
    rw [rho, div_mul_cancel₀ _ (by positivity)]
  rw [ha', b]
  push_cast
  field_simp
  ring

theorem diagonal_cancel (hm : 64 ≤ m) (q : ℝ) :
    (2 * (amplitude (2*m) / ((2*m:ℕ):ℝ)) * |residual m (scale m) q 0| -
      zeta m 27) / (rho m * scale m) ≤ 0.184 * b m := by
  rw [diagonal_identity hm q]
  linarith only [diagonal_price hm]

end Erdos1045.Box.Green
