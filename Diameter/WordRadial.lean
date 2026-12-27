module

public import Diameter.WordProjection
public import Diameter.FourierOpposite
public import Diameter.BoxFourier
public import Diameter.TailKernel

/-!
# The mean radial error and the center's spectral coordinates
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Word

open Real Secant Finset

variable {m : ℕ} [NeZero m] {z : Fin (2 * m) → ℂ}

theorem radiusLoss_nonneg (hf : Feasible z) (i : Fin (2 * m)) :
    0 ≤ radiusLoss z i := by
  apply sub_nonneg.mpr
  apply (Complex.re_le_norm _).trans
  rw [norm_half_ratio, div_le_iff₀ (by norm_num), one_mul]
  exact hf _ _

theorem radialError_nonneg (hf : Feasible z) (i : Fin (2 * m)) :
    0 ≤ radialError z i :=
  mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (cosine_nonneg m))
    (GridAngle.step_sin_pos m).le) (add_nonneg (radiusLoss_nonneg hf _) (radiusLoss_nonneg hf _))

theorem radialError_bound (hm : 2 ≤ m) (hf : Feasible z) :
    (∑ i, radialError z i) / ((2 * m : ℕ) : ℝ) ≤ Cone.deficit z / π := by
  have hm' : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hp : step m < π / 2 := by
    rw [step]
    exact div_lt_div_of_pos_left pi_pos zero_lt_two (by linarith)
  have hc : 0 < cos (step m) :=
    cos_pos_of_mem_Ioo ⟨by linarith only [pi_pos, step_pos m], hp⟩
  have hs := GridAngle.step_sin_pos m
  have ht := le_tan (step_pos m).le hp
  rw [tan_eq_sin_div_cos, le_div_iff₀ hc, step, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at ht
  have he : (∑ i, radiusLoss z (i + 1)) = ∑ i, radiusLoss z i :=
    Equiv.sum_comp (Equiv.addRight 1) _
  have hu := sum_nonneg (s := univ) fun i _ => radiusLoss_nonneg hf i
  simp only [radialError, ← mul_sum, sum_add_distrib, he]
  rw [deficit_sum]
  change _ ≤ ((2 * m : ℕ) : ℝ) * (∑ i, radiusLoss z i) / π
  push_cast
  have hm0 : 0 < (m : ℝ) := by positivity
  field_simp
  unfold step
  linarith only [mul_le_mul_of_nonneg_right ht hu]

theorem cyclic_normalCoord (z : Fin (2 * m) → ℂ) :
    Tail.grid (normalCoord z) = Spectral.centerQ z := by
  funext j
  obtain ⟨i, rfl⟩ := (ZMod.finEquiv (2 * m)).surjective j
  have hh : ZMod.finEquiv (2 * m) (half m) = (m : ZMod (2 * m)) := by
    rw [Box.toZ, val_half]
  rw [Tail.grid_apply, Spectral.centerQ, show 2 * m / 2 = m by omega,
    ← hh, ← map_add, ← Nat.cast_one (R := ZMod (2 * m)), Spectral.chord_cyclic,
    Spectral.chord_cyclic, normalCoord]
  push_cast
  ring

theorem cyclic_tangentCoord (z : Fin (2 * m) → ℂ) :
    Tail.grid (tangentCoord z) = Spectral.oppositeT z := by
  funext j
  obtain ⟨i, rfl⟩ := (ZMod.finEquiv (2 * m)).surjective j
  rw [Tail.grid_apply, Spectral.oppositeT, show 2 * m / 2 = m by omega,
    Spectral.chord_cyclic, tangentCoord]

theorem normalCoord_energy (z : Fin (2 * m) → ℂ) (hm : 2 ≤ m) :
    Box.V (normalCoord z) =
      ∑ h ∈ (Perimeter.layers (2 * m)).filter Odd, Spectral.g (2 * m) h * Spectral.covY z h := by
  rw [Box.V_eq_spectral (normalCoord_half z)]
  change Spectral.V (Tail.grid (normalCoord z)) = _
  rw [cyclic_normalCoord]
  exact Spectral.opposite_q (by omega) (even_two_mul _) z

theorem tangentCoord_energy (z : Fin (2 * m) → ℂ) (hm : 2 ≤ m) :
    Spectral.energy (Tail.realList (Tail.grid (tangentCoord z))) =
      ∑ h ∈ (Perimeter.layers (2 * m)).filter Even,
        (h : ℝ) * (((2 * m : ℕ) : ℝ) - h) / ((2 * m : ℕ) : ℝ) * Spectral.rowI z h m := by
  rw [cyclic_tangentCoord]
  have he := Spectral.opposite_t (by omega : 4 ≤ 2 * m) (even_two_mul _) z
  rw [show 2 * m / 2 = m by omega] at he
  exact he

end Erdos1045.Word
