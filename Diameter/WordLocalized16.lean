module

public import Diameter.WordCheck16
public import Diameter.ConeDualStep
public import Diameter.GraphConstants
public import Diameter.RegularGrid
public import Diameter.FourierPlain
public import Diameter.ProjectionPSD
import Diameter.BuildGroup0386

/-!
# Certified localization at order sixteen and common checks for the finite range
-/

@[expose] public section

namespace Erdos1045.Cone.Plain

variable {n : ℕ}

theorem gridChecks [NeZero n] (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) :
    GridChecks n :=
  ⟨fun _ hk hk' => RegularGrid.price_spec he hl hu hk hk',
    constants1_spec hl hu he, constants2_spec hl hu he⟩

theorem rectangles (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) :
    Rectangles n :=
  fun _ hj b _ hk => Spectral.Prices.valid hl hu he hj b hk

theorem matrixChecks (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) :
    Matrices n :=
  fun _ hj b => matrices he hl hu hj b

theorem localizes16 : Word.Localizes 8 :=
  localizes16_of_checks Dual.step (gridChecks (even_two_mul 8) le_rfl (by decide))
    (rectangles (even_two_mul 8) le_rfl (by decide))
    (matrixChecks (even_two_mul 8) le_rfl (by decide))

end Erdos1045.Cone.Plain
