module

public import Diameter.Defs
public import Diameter.SecantRadius
public import Diameter.IntervalMiddle
public import Diameter.WordRegion

/-!
# The full secant region from the two localization budgets

The angle and radius certificates cover all layers in the finite range.
The two numerical budgets are the sole remaining geometric input.
-/

@[expose] public section

namespace Erdos1045.Secant

open GridAngle

variable {m : ℕ} [NeZero m]

theorem region (h : Word.Localizes m) (hl : 8 ≤ m) (hu : m ≤ 63) :
    Word.Region m (Word.angles (2*m)) (Word.radii (2*m))
      (table (2*m)).tau (table (2*m)).delta := by
  apply h.region hl hu
  · exact fun _ hz hb _ hk hk' ↦ magnitude hl hu hz hb.2 hk hk'
  · intro z hz ho hg hb k hk hk' i
    exact middle (even_two_mul m) (by omega) (by omega) ho hg hz hb.1 hb.2 hk (by omega) i

theorem localized {s : Fin (2*m) → Bool} {z : Fin (2*m) → ℂ}
    (h : Word.Localizes m) (hl : 8 ≤ m) (hu : m ≤ 63)
    (hz : Optimal z) (hr : Word.Realization s z) :
    Localized s grid mid z (table (2*m)).tau (table (2*m)).delta
      (Word.angles (2*m)) (Word.radii (2*m)) :=
  (region h hl hu).localized hz hr

end Erdos1045.Secant
