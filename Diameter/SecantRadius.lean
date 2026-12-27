module

public import Diameter.Defs
public import Diameter.IntervalArc
public import Diameter.IntervalLayers
import Diameter.BuildAfterMatrixRoot66Part0

/-!
# Chord length caps at even orders from 16 to 126

For every layer before the half-period the test uses either the diameter
bound or the entropy of the edges on the shorter arc. At the half-period
the sine is one and the exact diameter bound applies.
-/

@[expose] public section

namespace Erdos1045.Secant

open GridAngle

def radiusChecks (m : ℕ) : Bool :=
  decide (radiusCap (2*m) m = 1) &&
    (List.range (m-1)).all fun j ↦
      decide (ArcTest (2*m) (j+1) (table (2*m)).U
        (radiusCap (2*m) (j+1)) (entropyRadius (2*m) (j+1)))

variable {m k : ℕ}

set_option maxRecDepth 14000 in
set_option maxHeartbeats 60000000 in
theorem radii_checked (hl : 8 ≤ m) (hu : m ≤ 63) : radiusChecks m = true := by
  interval_cases m <;> decide +kernel

theorem radius_test (hl : 8 ≤ m) (hu : m ≤ 63) (hk : 1 ≤ k) (hk' : k < m) :
    ArcTest (2*m) k (table (2*m)).U (radiusCap (2*m) k) (entropyRadius (2*m) k) := by
  have h := (Bool.and_eq_true _ _).mp (radii_checked hl hu)
  have h₁ := List.all_eq_true.mp h.2 (k - 1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hk] at h₁
  exact of_decide_eq_true h₁

theorem magnitude [NeZero m] {z : Fin (2*m) → ℂ} (hl : 8 ≤ m) (hu : m ≤ 63)
    (hz : Optimal z) (he : Perimeter.V z 1 1 ≤ ((table (2*m)).U : ℝ))
    (hk : 1 ≤ k) (hk' : k ≤ m) (i : Fin (2*m)) :
    ‖Cone.ratio z k i‖ ≤ (radiusCap (2*m) k : ℝ) := by
  have hh : k ∈ Perimeter.layers (2*m) := Perimeter.mem_layers.mpr ⟨hk, by omega⟩
  rcases lt_or_eq_of_le hk' with h | rfl
  · exact (radius_test hl hu hk h).bound hz.1 hz.injective hh he i
  · apply chord_le hz.1 hz.injective hh _ i
    have hc : radiusCap (2*k) k = 1 :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp (radii_checked hl hu)).1
    have ha : Perimeter.angle (2*k) k = Real.pi / 2 := by
      have hp : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      unfold Perimeter.angle
      push_cast
      field_simp
    left
    rw [ha, Real.sin_pi_div_two, hc, Rat.cast_one, mul_one]

end Erdos1045.Secant
