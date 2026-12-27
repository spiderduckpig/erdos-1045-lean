module

public import Diameter.SmallSelected14
public import Diameter.GraphShort
public import Diameter.SmallAnchor14
public import Diameter.SaturationCert14R227
public import Diameter.SaturationCert14R261
public import Diameter.SmallCert14R294
public import Diameter.GraphCert14R304
public import Diameter.GraphCert14R310
public import Diameter.GraphCert14R314
public import Diameter.GraphCert14R319
public import Diameter.GraphCert14R323

@[expose] public section

namespace Erdos1045

open Sine Stationary Stationary.Order14

namespace Small

theorem selected14 : Selected14 where
  r227 := Cert14R227.exclude
  r261 := Cert14R261.exclude
  r294 := Cert14R294.exclude_sliced
  r304 := Cert14R304.exclude
  r310 := Cert14R310.exclude
  r314 := Cert14R314.exclude
  r319 := Cert14R319.exclude
  r321 := Cert14R321.winner
  r323 := Cert14R323.exclude

theorem matched14_of_perfect
    (hp : ∀ {z : Fin 14 → ℂ}, Optimal z → ∃ u, Cone.Perfect z u)
    {z : Fin 14 → ℂ} (hz : Optimal z) : Matches z (points root) :=
  selected14.matched (fun p hw ho => p.matched14 hw (hp ho)) hz

end Small

end Erdos1045
