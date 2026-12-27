module

public import Diameter.Defs
public import Diameter.BoxGreen
public import Diameter.BoxTrialBound
import Diameter.BuildAfterMatrixRoot66

/-!
# Normalization and diagonal term for the support estimate

The three mode pairs at ±3, ±5 and ±7 alone bound the diagonal from
below by more than half the scale. Every omitted term is nonnegative.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green

open Real Finset Spectral

variable {m : ℕ}

private theorem angle_range (hm : 64 ≤ m) : 0 < a m ∧ a m ≤ 1 / 32 := by
  have hn : (128 : ℝ) ≤ ((2*m:ℕ):ℝ) := by exact_mod_cast (show 128 ≤ 2*m by omega)
  have hp : 0 < ((2*m:ℕ):ℝ) := by linarith
  exact ⟨div_pos pi_pos hp, (div_le_iff₀ hp).mpr (by linarith [pi_lt_four])⟩

theorem scale_ge_one (hm : 64 ≤ m) : 1 ≤ scale m := by
  obtain ⟨ha, hu⟩ := angle_range hm
  exact (one_le_div ha).mpr (le_tan ha.le (by linarith [pi_gt_three]))

theorem rho_ge_one (hm : 64 ≤ m) : 1 ≤ rho m :=
  (one_le_div (by positivity : 0 < π/2)).mpr (amplitude_lower (by omega))

theorem scale_le_1001 (hm : 64 ≤ m) : scale m ≤ 1.001 := by
  obtain ⟨ha, hu⟩ := angle_range hm
  have h : 1 ≤ 1.001 * cos (a m) := by
    linarith only [one_sub_sq_div_two_le_cos (x := a m), pow_le_pow_left₀ ha.le hu 2]
  have hc : 0 < cos (a m) := by linarith
  rw [scale, div_le_iff₀ ha, tan_eq_sin_div_cos, div_le_iff₀ hc]
  linarith only [sin_le ha.le, mul_le_mul_of_nonneg_left h ha.le]

private theorem gamma_simple {p : ℕ} (ho : Odd p) (hp : 3 ≤ p) (hn : p+3 ≤ 2*m) :
    1 / ((p:ℝ)+1) - 1 / ((2*m:ℕ):ℝ) ≤ gamma (2*m) p := by
  let : NeZero (2*m) := ⟨by omega⟩
  have hu := u_pos (n := 2*m) (j := p) (by omega) (by omega)
  have hs := sine_pos (n := 2*m) (j := 1) (by decide) (by omega)
  have hu' : u (2*m) p ≤ (p:ℝ) :=
    (div_le_iff₀ hs).mpr (sine_le_mul (by omega) (by omega))
  have hl : 0 ≤ 1 / ((p:ℝ)+1) - 1 / ((2*m:ℕ):ℝ) := by
    refine sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast (show p+1 ≤ 2*m by omega)
  rw [gamma_eq_g ho]
  exact ((le_div_iff₀ (pow_pos hu 2)).mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hu' 2) hl)).trans (gamma_trial hp hn)

theorem diagonal_pairs (hm : 64 ≤ m) :
    gamma (2*m) 3 + gamma (2*m) 5 + gamma (2*m) 7 ≤ kernel (2*m) 0 := by
  let J : Finset ℕ := {3, 5, 7, 2*m-3, 2*m-5, 2*m-7}
  have hs : J ⊆ range (2*m) := by
    intro i hi
    simp only [J, mem_insert, mem_singleton] at hi
    exact mem_range.mpr (by omega)
  have ht := sum_le_sum_of_subset_of_nonneg (f := gamma (2*m)) hs
    (fun i _ _ => gamma_nonneg _ i)
  have he : kernel (2*m) 0 = (∑ l ∈ range (2*m), gamma (2*m) l) / 2 := by
    simp only [kernel, wave, Int.cast_zero, mul_zero, cos_zero, mul_one,
      ← Fin.sum_univ_eq_sum_range (gamma (2*m)), sum_div]
  unfold J at ht
  simp (disch := simp; omega) only [sum_insert, sum_singleton] at ht
  rw [gamma_reflect (by decide : Odd 3) (by omega),
    gamma_reflect (by decide : Odd 5) (by omega),
    gamma_reflect (by decide : Odd 7) (by omega)] at ht
  rw [he]
  linarith only [ht]

theorem diagonal_ge (hm : 64 ≤ m) : scale m ≤ 2 * kernel (2*m) 0 := by
  have hn : (128 : ℝ) ≤ ((2*m:ℕ):ℝ) := by exact_mod_cast (show 128 ≤ 2*m by omega)
  have h₀ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 128) hn
  have h₃ := gamma_simple (m := m) (by decide : Odd 3) (by decide) (by omega)
  have h₅ := gamma_simple (m := m) (by decide : Odd 5) (by decide) (by omega)
  have h₇ := gamma_simple (m := m) (by decide : Odd 7) (by decide) (by omega)
  simp only [Nat.cast_ofNat] at h₃ h₅ h₇
  linarith only [h₀, h₃, h₅, h₇, diagonal_pairs hm, scale_le_1001 hm]

end Erdos1045.Box.Green
