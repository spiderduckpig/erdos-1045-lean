module

public import Diameter.RegularGrid
import Diameter.BuildAfterFourierJointSine

/-!
# Chord data at orders twelve and fourteen

Doubling both the order and the layer preserves the chord angle. This lets
the short cone proof use the verified data at orders 24 and 28 directly.
-/

@[expose] public section

namespace Erdos1045.Cone.Low

open Perimeter Real

def S (n k : ℕ) := RegularGrid.S (2*n) (2*k)
def C (n k : ℕ) := RegularGrid.C (2*n) (2*k)
def M (n k : ℕ) := RegularGrid.M (2*n) (2*k)
noncomputable def price (n k : ℕ) := RegularGrid.price (2*n) (2*k)

theorem double_angle (n k : ℕ) : angle (2*n) (2*k) = angle n k := by
  simp only [angle, Nat.cast_mul, Nat.cast_ofNat]
  rw [← mul_assoc, mul_comm π (2 : ℝ), mul_assoc,
    mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

variable {n k : ℕ}

theorem S_spec (hn : n = 12 ∨ n = 14) (hk : k ≤ n/2) :
    (S n k : ℝ) ≤ sin (angle n k) * RegularGrid.D ∧
    sin (angle n k) * RegularGrid.D ≤ (S n k : ℝ) + 2 := by
  simpa only [S, double_angle] using
    RegularGrid.S_spec (k := 2*k) (even_two_mul n) (by omega) (by omega) (by omega)

theorem C_spec (hn : n = 12 ∨ n = 14) (hk : k ≤ n/2) :
    (C n k : ℝ) ≤ cos (angle n k) * RegularGrid.D ∧
    cos (angle n k) * RegularGrid.D ≤ (C n k : ℝ) + 2 := by
  simpa only [C, double_angle] using
    RegularGrid.C_spec (k := 2*k) (even_two_mul n) (by omega) (by omega) (by omega)

theorem S_pos (hn : n = 12 ∨ n = 14) (hk : k ∈ layers n) : 0 < S n k := by
  obtain ⟨h₁,h₂⟩ := mem_layers.mp hk
  exact RegularGrid.S_pos (k := 2*k) (even_two_mul n) (by omega) (by omega)
    (mem_layers.mpr ⟨by omega,by omega⟩)

theorem price_spec (hn : n = 12 ∨ n = 14) (hk : 0 < k) (hk' : k < n/2) :
    Simple (angle n k) (price n k) := by
  simpa only [price, double_angle] using
    RegularGrid.price_spec (k := 2*k) (even_two_mul n) (by omega) (by omega)
      (by omega) (by omega)

end Erdos1045.Cone.Low
