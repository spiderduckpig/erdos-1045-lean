module

public import Diameter.ConvexLowData
public import Diameter.ProjectionLowOrderBound
import Diameter.BuildAfterStationaryAngles60

/-!
# Harmonic checks for the two short chains

The first harmonic and the central harmonic have separate tests. Every
other row uses the full two-by-two determinant with outward rounding.
-/

@[expose] public section

namespace Erdos1045.Cone.Low

open Perimeter Harmonic

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem harmonic_inputs {n j : ℕ} (hn : n = 12 ∨ n = 14) (hj : j < stages n) (b : Bool) :
    acceptable n (input n j b) = true := by
  rcases hn with rfl | rfl <;> norm_num [stages] at hj <;>
    interval_cases j <;> cases b <;> decide +kernel

theorem matrices {n j : ℕ} (hn : n = 12 ∨ n = 14) (hj : j < stages n) (b : Bool) :
    let w := (input n j b).real
    ∀ h ∈ layers n, MatrixCheck n h (w.P n h 0) (w.Q n h 0) (w.R n h 0) :=
  fun _ hh => Harmonic.sound (by omega) (by omega) (harmonic_inputs hn hj b) hh

end Erdos1045.Cone.Low
