module

public import Diameter.FourierJointSine
public import Diameter.SecantJointData
public import Mathlib.Tactic.IntervalCases
import Diameter.BuildAfterStationarySamples78Part01

/-!
# Common comparison coefficients for the 81 layers at orders 22 to 32
-/

@[expose] public section

namespace Erdos1045.Secant.Joint

open GridAngle

def radiusRat (a : ℕ) : ℚ := (a:ℚ) / 10^12

theorem radiusRat_eq (a : ℕ) : (radiusRat a : ℝ) = scaled a := by
  simp only [radiusRat, scaled, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]

def checkLayer (m a : ℕ) : Bool :=
  let t := ticks m
  let x := radiusRat (t.x a)
  diskTest (angleCap (2*m) a) (radiusCap (2*m) a) x
      (radiusRat (t.sd a)) (radiusRat (t.sh a)) (radiusRat (t.sL a))
      (radiusRat (t.sK a)) (radiusRat (t.sc a)) (radiusRat (t.l a)) (radiusRat (t.k a)) &&
    errorTest x (radiusRat t.ae) (radiusRat t.ao) (radiusRat (t.D a)) &&
    sineTest (2*m) a x

def checkLayers (m : ℕ) : Bool :=
  (List.range m).all fun j ↦ checkLayer m (j+1)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem layers_checked {m : ℕ} (hl : 11 ≤ m) (hu : m ≤ 16) :
    checkLayers m = true := by
  interval_cases m <;> decide +kernel

theorem layer_checked {m a : ℕ} (hl : 11 ≤ m) (hu : m ≤ 16) (ha : 1 ≤ a) (ha' : a ≤ m) :
    checkLayer m a = true := by
  have hh := List.all_eq_true.mp (layers_checked hl hu) (a-1)
    (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel ha] using hh

end Erdos1045.Secant.Joint
