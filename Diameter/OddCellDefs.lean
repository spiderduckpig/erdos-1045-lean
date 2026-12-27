module

public import Diameter.Defs
public import Diameter.BoxGreen
public import Diameter.BoxSpectral
import Diameter.BuildAfterBoxChartSmooth

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green

/-- The attenuation of a positive frequency under cell averaging. -/
def sinc (n l : ℕ) : ℝ := Real.sin (Box.angle n l) / Box.angle n l

/-- Modulus of the discrete Fourier coefficient at frequency l. -/
def mode {n : ℕ} (f : Fin n → ℝ) (l : ℕ) : ℝ := Real.sqrt (Box.power f l)

end Erdos1045.Box.Green
