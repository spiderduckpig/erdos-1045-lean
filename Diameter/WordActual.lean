module

public import Diameter.WordDirect
public import Diameter.WordThrough46
public import Diameter.RegularActual48
public import Diameter.RegularActual50
public import Diameter.ConeSelected52
public import Diameter.ConeSelected54
public import Diameter.ConeSelected56
public import Diameter.ConeSelected58
public import Diameter.BaseFinal60
public import Diameter.SecantActual62
public import Diameter.SecantActual64
public import Diameter.EvenSelected66
public import Diameter.ConeSelected68
public import Diameter.ConeSelected70
public import Diameter.SecantActual72
public import Diameter.BoxActual74
public import Diameter.BaseFinal76
public import Diameter.BoxActual78
public import Diameter.OddFinal80
public import Diameter.PerimeterFinal82
public import Diameter.ProjectionFinal84
public import Diameter.FiltersFinal86
public import Diameter.EvenSelected88
public import Diameter.IntervalActual90
public import Diameter.FrozenFinal92
public import Diameter.FourierSelected94
public import Diameter.ProjectionFinal96
public import Diameter.BaseFinal98
public import Diameter.Global100
public import Diameter.StationaryFinal102
public import Diameter.PerimeterFinal104
public import Diameter.MatrixFinal106
public import Diameter.IntervalActual108
public import Diameter.EvenSelected110
public import Diameter.FiltersFinal112
public import Diameter.RegularActual114
public import Diameter.Global116
public import Diameter.Global118
public import Diameter.PerimeterFinal120
public import Diameter.OddFinal122
public import Diameter.TailFinal124
public import Diameter.TailFinal126

/-!
# The classification from the individual stationary comparisons
-/

@[expose] public section

namespace Erdos1045.Word

theorem orders48_126 : Orders48_126 where
  n48 := Secant.Order48.classified
  n50 := Secant.Order50.classified
  n52 := Secant.Order52.classified
  n54 := Secant.Order54.classified
  n56 := Secant.Order56.classified
  n58 := Secant.Order58.classified
  n60 := Secant.Order60.classified
  n62 := Secant.Order62.classified
  n64 := Secant.Order64.classified
  n66 := Secant.Order66.classified
  n68 := Secant.Order68.classified
  n70 := Secant.Order70.classified
  n72 := Secant.Order72.classified
  n74 := Secant.Order74.classified
  n76 := Secant.Order76.classified
  n78 := Secant.Order78.classified
  n80 := Secant.Order80.classified
  n82 := Secant.Order82.classified
  n84 := Secant.Order84.classified
  n86 := Secant.Order86.classified
  n88 := Secant.Order88.classified
  n90 := Secant.Order90.classified
  n92 := Secant.Order92.classified
  n94 := Secant.Order94.classified
  n96 := Secant.Order96.classified
  n98 := Secant.Order98.classified
  n100 := Secant.Order100.classified
  n102 := Secant.Order102.classified
  n104 := Secant.Order104.classified
  n106 := Secant.Order106.classified
  n108 := Secant.Order108.classified
  n110 := Secant.Order110.classified
  n112 := Secant.Order112.classified
  n114 := Secant.Order114.classified
  n116 := Secant.Order116.classified
  n118 := Secant.Order118.classified
  n120 := Secant.Order120.classified
  n122 := Secant.Order122.classified
  n124 := Secant.Order124.classified
  n126 := Secant.Order126.classified

theorem direct_through : Secant.Through 63 :=
  orders48_126.through Secant.through46

theorem direct_classification : EvenClassification :=
  roots16_32.assemble_direct Secant.through46 orders48_126

end Erdos1045.Word
