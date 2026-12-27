module

public import Diameter.SmallSelected12
public import Diameter.GraphShort
public import Diameter.SmallAnchor12
public import Diameter.SaturationCert12R81
public import Diameter.SaturationCert12R91Sliced
public import Diameter.SaturationCert12R95
public import Diameter.SaturationCert12R100

@[expose] public section

namespace Erdos1045

open Sine Stationary Stationary.Order12

namespace Small

theorem selected12 : Selected12 where
  r81 := Cert12R81.exclude
  r91 := Cert12R91.exclude_sliced
  r95 := Cert12R95.exclude
  r99 := Cert12R99.winner
  r100 := Cert12R100.exclude

theorem matched12_of_perfect
    (hp : ∀ {z : Fin 12 → ℂ}, Optimal z → ∃ u, Cone.Perfect z u)
    {z : Fin 12 → ℂ} (hz : Optimal z) : Matches z (points root) :=
  selected12.matched (fun p hw ho => p.matched12 hw (hp ho)) hz

end Small

end Erdos1045
