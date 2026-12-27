module

public import Diameter.ProjectionPSDSound
public import Diameter.ProjectionPSDRows

/-!
# Finite matrix replay for all 56 orders
-/

@[expose] public section

namespace Erdos1045.Cone.Plain

open Perimeter

theorem matrices_of_grid {n j : ℕ} (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126)
    (hg : PSD.Grid n) (hj : j < stages n) (b : Bool) :
    let w := (input n j b).real
    ∀ h ∈ layers n, MatrixCheck n h (w.P n h (constants2 n)) (w.Q n h (constants2 n))
      (w.R n h (constants2 n)) :=
  PSD.sound hl hu hg (PSD.checks he hl hu) hj b

end Erdos1045.Cone.Plain
