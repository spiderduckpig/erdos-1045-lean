module

public import Diameter.Defs
public import Diameter.FiltersEven
public import Diameter.FrozenRMS
public import Diameter.TailOmega
import Diameter.BuildAfterMatrixRoot62Mid

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Filters

open Tail Real

theorem angular_norms {n : ℕ} [NeZero n] {θ : Fin n → ℝ} {τ t S o : ℝ}
    (ha : Angular (Tail.grid θ) τ t S) (ho : 0 ≤ o) (ho' : 8 ≤ (n:ℝ)*o^2) :
    Frozen.RMS (fun i => Real.sin (θ i)) (1.031*S/n) ∧
    Frozen.RMS (Tail.omegaField (fun i => Real.sin (θ i))) (o*S) ∧
    Frozen.RMS (Tail.omegaField (fun i => 1-Real.cos (θ i))) (t*o*S) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hs := ha.norm
  have h : Frozen.RMS (omegaField (fun i => sin (θ i))) (o*S) := by
    refine ⟨mul_nonneg ho hs, ?_⟩
    rw [mul_pow]
    exact (omega_mean (fun i => sin (θ i)) ha.value.le).trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hn).mpr (ho'.trans_eq (mul_comm _ _))) (sq_nonneg _))
  refine ⟨⟨by positivity, ?_⟩, h, ?_⟩
  · have hn' : 34 ≤ (n:ℝ) := by exact_mod_cast ha.order
    have ht : 0 ≤ ∑ i, sin (grid θ i)^2 := by positivity
    have hg : (n:ℝ) * (∑ i, sin (grid θ i)^2) ≤ (1.031*S)^2 := by
      linarith only [ha.gap, mul_le_mul_of_nonneg_right hn' ht, sq_nonneg S]
    rw [mean, ← sum_grid, ← div_eq_inv_mul, div_pow, sq (n:ℝ), ← div_div,
      div_le_div_iff_of_pos_right hn, le_div_iff₀ hn, mul_comm]
    exact hg
  · rw [mul_assoc]
    refine (h.abs_list.smul ha.positive).major fun i => ?_
    have hd := ha.distortion (ZMod.finEquiv n (i+1)) (ZMod.finEquiv n i)
    simp only [Spectral.loss, grid_apply] at hd
    simp only [omegaField, abs_mul, abs_of_nonneg (show 0 ≤ (n:ℝ)/2 by positivity)]
    rw [mul_left_comm t]
    exact mul_le_mul_of_nonneg_left hd (by positivity)

end Erdos1045.Filters
