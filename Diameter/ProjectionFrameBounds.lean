module

public import Diameter.MatrixFixedPair
import Diameter.BuildAfterSecantTicks34

/-!
# Error estimate for a product of two frame coordinates and one coefficient
-/

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed

structure BoundedBall (a : Ball) (x e : ℤ) : Prop where
  center : |a.c| ≤ x
  radius : |a.r| ≤ e

instance (a : Ball) (x e : ℤ) : Decidable (BoundedBall a x e) :=
  decidable_of_iff (|a.c| ≤ x ∧ |a.r| ≤ e) ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩

variable {a b c : Ball} {x y e f : ℤ}

theorem BoundedBall.neg (ha : BoundedBall a x e) : BoundedBall (-a) x e := by
  exact ⟨by change |-a.c| ≤ x; rw [abs_neg]; exact ha.center, ha.radius⟩

theorem BoundedBall.prod (ha : BoundedBall a x e) (hb : BoundedBall b y f) :
    BoundedBall (rawMul a b) (x*y) (x*f + y*e + e*f) := by
  have hy := (abs_nonneg _).trans hb.center
  constructor
  · rw [rawMul,abs_mul]
    exact mul_le_mul ha.center hb.center (abs_nonneg _) ((abs_nonneg _).trans ha.center)
  · rw [rawMul]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · apply (abs_add_le _ _).trans
      simp only [abs_mul,abs_abs]
      exact add_le_add
        (mul_le_mul ha.center hb.radius (abs_nonneg _) ((abs_nonneg _).trans ha.center))
        (mul_le_mul hb.center ha.radius (abs_nonneg _) hy)
    · rw [abs_mul]
      exact mul_le_mul ha.radius hb.radius (abs_nonneg _) ((abs_nonneg _).trans ha.radius)

abbrev FrameSmall (a : Ball) := BoundedBall a (10^22) (10^4)
abbrev CoeffSmall (a : Ball) := BoundedBall a (10^29) (10^10)

theorem frame_radius (ha : FrameSmall a) (hb : FrameSmall b) (hc : CoeffSmall c) :
    (rawMul (rawMul a b) c).r ≤ (4*10^55 : ℤ) :=
  (le_abs_self _).trans (((ha.prod hb).prod hc).radius.trans (by decide))

end Erdos1045.SecantMatrix.Fixed
