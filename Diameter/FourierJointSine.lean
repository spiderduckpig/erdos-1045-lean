module

public import Diameter.FourierJointCheck
public import Diameter.RegularGrid
import Diameter.BuildAfterProjectionLowOrderBound

/-!
# Fixed-point sine tests for the reference radius
-/

@[expose] public section

namespace Erdos1045.Secant.Joint

open Real
open RegularGrid (S D)

def sineTest (n k : ℕ) (x : ℚ) : Bool :=
  decide ((273/100:ℚ)/n * (min k (n/2-k) : ℕ) * ((S n 1:ℚ) + 2) ≤ x * S n k)

theorem sine_sound {n k : ℕ} {x : ℚ} (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126)
    (hk : k ≤ n/2) (hx : 0 ≤ (x:ℝ)) (ht : sineTest n k x = true) :
    2.73 / (n:ℝ) * (min k (n/2-k) : ℕ) * sin (π/n) ≤
      (x:ℝ) * sin (π * k / n) := by
  have hh : (273/100:ℝ) / n * (min k (n/2-k) : ℕ) * ((S n 1:ℝ) + 2) ≤
      (x:ℝ) * S n k := by
    have hv := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true ht)
    push_cast at hv
    rw [Nat.cast_min]
    exact hv
  have h₁ := (RegularGrid.S_spec he hl hu (by omega : 1 ≤ n/2)).2
  have h₂ := (RegularGrid.S_spec he hl hu hk).1
  simp only [Perimeter.angle, Nat.cast_one, mul_one] at h₁ h₂
  apply le_of_mul_le_mul_right _ RegularGrid.D_pos
  rw [mul_assoc _ (sin (π / n)), mul_assoc (x:ℝ), show (2.73:ℝ) = 273/100 by norm_num]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans
    (hh.trans (mul_le_mul_of_nonneg_left h₂ hx))

end Erdos1045.Secant.Joint
