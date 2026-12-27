module

public import Diameter.ProjectionJointFixed
import Diameter.BuildAfterMatrixFrame104

/-!
# Nonzero denominators at orders 22 through 32
-/

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem sector_ready {m : ℕ} (hl : 11 ≤ m) (hu : m ≤ 16) : SectorReady m := by
  interval_cases m <;> decide +kernel

end Erdos1045.SecantMatrix.Joint
