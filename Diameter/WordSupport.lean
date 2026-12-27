module

public import Diameter.WordPotential
public import Diameter.WordAngular

/-!
# The neighboring-diameter support bound

The conclusion uses the covariance sums of the chord-layer comparison.
The two spectral prices are bounds on the squares of the constants.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Word

open Real Spectral Perimeter
open Tail (grid realList)

variable {n m : ℕ} [NeZero n] [NeZero m]
  {z : Fin (2 * m) → ℂ} {B C₁ C₂ : ℝ}

/-- Energy of the center's normal edge field. -/
def centerEnergy (x : Fin n → ℂ) : ℝ :=
  ∑ h ∈ (layers n).filter Odd, g n h * covY x h

/-- Energy of the imaginary part of the opposite chord field. -/
def tangentEnergy (x : Fin n → ℂ) : ℝ :=
  ∑ h ∈ (layers n).filter Even, (h : ℝ) * ((n : ℝ) - h) / n * rowI x h (n / 2)

theorem centerEnergy_eq (hm : 2 ≤ m) (z : Fin (2 * m) → ℂ) :
    centerEnergy z = Box.V (normalCoord z) := (normalCoord_energy z hm).symm

theorem tangentEnergy_eq (hm : 2 ≤ m) (z : Fin (2 * m) → ℂ) :
    tangentEnergy z = energy (realList (grid (tangentCoord z))) := by
  rw [tangentEnergy, show 2 * m / 2 = m by omega]
  exact (tangentCoord_energy z hm).symm

theorem centerEnergy_nonneg (hm : 2 ≤ m) (z : Fin (2 * m) → ℂ) : 0 ≤ centerEnergy z := by
  rw [centerEnergy_eq hm]
  exact Box.V_nonneg _

theorem tangentEnergy_nonneg (hm : 2 ≤ m) (z : Fin (2 * m) → ℂ) : 0 ≤ tangentEnergy z := by
  rw [tangentEnergy_eq hm]
  exact Sine.energy_nonneg _

/-- The two projected neighboring chords give a global upper estimate
before any opposite contacts are known. -/
theorem support_bound (hm : 2 ≤ m) (hf : Feasible z)
    (hb : ∀ s : Fin (2 * m) → Bool, Anti s → Box.score s ≤ B)
    (hp : 0 ≤ C₁) (hq : 0 ≤ C₂)
    (h₁ : 2 * (∑ k : ZMod (2 * m), Box.gamma (2 * m) k.val) ≤ π ^ 2 * C₁)
    (h₂ : ∀ k : ZMod (2 * m),
      4 * ((2 * m : ℕ) : ℝ) ^ 3 * sine (2 * m) k.val ^ 2 * Box.gamma (2 * m) k.val ≤
        C₂ * ((k.val : ℝ) * (((2 * m : ℕ) : ℝ) - (k.val : ℝ)))) :
    centerEnergy z ≤ B + √(centerEnergy z) *
      (√C₁ * Cone.deficit z + √C₂ * √(tangentEnergy z) / ((2 * m : ℕ) : ℝ)) := by
  rw [centerEnergy_eq hm, tangentEnergy_eq hm]
  have ha := Sine.angular_estimate (by omega : 2 ≤ 2 * m) (even_two_mul m) hq h₂
    (grid (tangentCoord z)) (normalCoord z)
  have hb' := radial_estimate hm hf hp h₁ (normalCoord z)
  refine (normalCoord_support hf hb).trans ?_
  have he := (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num : (0 : ℝ) ≤ 2)).trans ha
  linarith only [he, hb']

end Erdos1045.Word
