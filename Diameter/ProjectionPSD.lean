module

public import Diameter.ProjectionPSDFinite
public import Diameter.RegularGridSpectral

/-!
# The matrix test for all finite cone prices
-/

@[expose] public section

namespace Erdos1045.Cone.Plain

open Perimeter RegularGrid

theorem matrixGrid {n : ℕ} (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) : PSD.Grid n := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨fun _ hh _ hk => A_spec he hl hu hh hk, fun _ hh _ hk => B_spec he hl hu hh hk,
    fun _ hh => G_spec he hl hu hh⟩

theorem matrices {n j : ℕ} (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126)
    (hj : j < stages n) (b : Bool) :
    let w := (input n j b).real
    ∀ h ∈ layers n, MatrixCheck n h (w.P n h (constants2 n)) (w.Q n h (constants2 n))
      (w.R n h (constants2 n)) :=
  matrices_of_grid he hl hu (matrixGrid he hl hu) hj b

end Erdos1045.Cone.Plain
