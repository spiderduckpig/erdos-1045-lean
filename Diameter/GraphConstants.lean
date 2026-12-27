module

public import Diameter.GraphConstantsSound
public import Diameter.RegularGridSpectral
import Diameter.BuildGroup0373

/-!
# Certified box constants for each even order from 16 to 126
-/

@[expose] public section

namespace Erdos1045.Cone

variable {n : ℕ} [NeZero n]

theorem constants1_spec (hn : 16 ≤ n) (hu : n ≤ 126) (he : Even n) :
    2 * (∑ k : ZMod n, Box.gamma n k.val) ≤ Real.pi^2 * constants1 n :=
  BoxTest.first hn hu he (fun _ hh => RegularGrid.G_spec he hn hu hh)

theorem constants2_spec (hn : 16 ≤ n) (hu : n ≤ 126) (he : Even n) (k : ZMod n) :
    4 * (n:ℝ)^3 * Spectral.sine n k.val ^ 2 * Box.gamma n k.val ≤
      constants2 n * ((k.val:ℝ) * (n - (k.val:ℝ))) :=
  BoxTest.second hn hu he (fun _ hh => RegularGrid.G_spec he hn hu hh)
    (fun _ hk => (RegularGrid.S_spec he hn hu hk).2) k

end Erdos1045.Cone
