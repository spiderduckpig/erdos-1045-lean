module

public import Diameter.Defs
public import Diameter.BoxTrial

/-!
# Third Fourier coefficient of the canonical balanced word
-/

@[expose] public section

noncomputable section

namespace Erdos1045.EvenTrial

open Spectral

variable {m : ℕ}

theorem power_three (hn : 128 ≤ 2 * m) :
    0.98 ≤ Box.power (Box.field (Word.canonical m)) 3 := by
  let n := 2 * m
  have hN : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have hu := Box.u_trial_bound (by decide : 3 ≤ 3) (show 13 * 3 ≤ 4 * n by unfold n; omega)
  rw [Nat.cast_ofNat] at hu
  have h₃ : u n 3 ≤ 3 := by nlinarith only [hu, sq_nonneg (3 / (n : ℝ))]
  have h₄ := pow_le_pow_left₀ (u_pos (by decide : 0 < 3) (show 3 < n by unfold n; omega)).le h₃ 2
  have hd : (3 : ℝ) / n ≤ 0.025 := by rw [div_le_iff₀ hpos]; linarith
  have hb := Box.bracket_lower (by omega : 3 ≤ m) (by decide : Odd 1)
  rw [mul_one, Nat.cast_ofNat] at hb
  have hp := Box.power_trial (by omega : 3 ≤ m) (by decide : Odd 3) (by omega)
  refine le_trans ?_ hp
  rw [le_div_iff₀ (pow_pos (u_pos (by decide) (by omega)) 2)]
  change 0.98 * u n 3 ^ 2 ≤ _
  change 9 * (1 - 3 * (3 / (n : ℝ)) ^ 2) ≤ Box.bracket m 3 at hb
  linarith only [h₄, hb, pow_le_pow_left₀ (by positivity) hd 2]

end Erdos1045.EvenTrial
