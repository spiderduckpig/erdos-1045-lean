module

public import Diameter.Defs
public import Diameter.SecantCenters
public import Diameter.SecantClose48
public import Diameter.SecantClose50
public import Diameter.SecantClose52
public import Diameter.SecantClose54
public import Diameter.SecantClose56
public import Diameter.SecantClose58
public import Diameter.SecantClose60
public import Diameter.SecantClose62
public import Diameter.SecantClose64
public import Diameter.SecantClose66
public import Diameter.SecantClose68
public import Diameter.SecantClose70
public import Diameter.SecantClose72
public import Diameter.SecantClose74
public import Diameter.SecantClose76
public import Diameter.SecantClose78
public import Diameter.SecantClose80
public import Diameter.SecantClose82
public import Diameter.SecantClose84
public import Diameter.SecantClose86
public import Diameter.SecantClose88
public import Diameter.SecantClose90
public import Diameter.SecantClose92
public import Diameter.SecantClose94
public import Diameter.SecantClose96
public import Diameter.SecantClose98
public import Diameter.SecantClose100
public import Diameter.SecantClose102
public import Diameter.SecantClose104
public import Diameter.SecantClose106
public import Diameter.SecantClose108
public import Diameter.SecantClose110
public import Diameter.SecantClose112
public import Diameter.SecantClose114
public import Diameter.SecantClose116
public import Diameter.SecantClose118
public import Diameter.SecantClose120
public import Diameter.SecantClose122
public import Diameter.SecantClose124
public import Diameter.SecantClose126

/-!
# Comparison at every proposed stationary center
-/

@[expose] public section

namespace Erdos1045.Secant.Replay

theorem direct_comparisons : ComparisonRows where
  ord48 := fun r he ↦
    ⟨Order48.priceL 65280, Order48.priceK 65280, Order48.winner r he⟩
  ord50 := fun r he ↦
    ⟨Order50.priceL 65280, Order50.priceK 65280, Order50.winner r he⟩
  ord52 := fun r he ↦
    ⟨Order52.priceL 130560, Order52.priceK 130560, Order52.winner r he⟩
  ord54 := fun r he ↦
    ⟨Order54.priceL 261632, Order54.priceK 261632, Order54.winner r he⟩
  ord56 := fun r he ↦
    ⟨Order56.priceL 261632, Order56.priceK 261632, Order56.winner r he⟩
  ord58 := fun r he ↦
    ⟨Order58.priceL 523264, Order58.priceK 523264, Order58.winner r he⟩
  ord60 := fun r he ↦
    ⟨Order60.priceL 1047552, Order60.priceK 1047552, Order60.winner r he⟩
  ord62 := fun r he ↦
    ⟨Order62.priceL 1047552, Order62.priceK 1047552, Order62.winner r he⟩
  ord64 := fun r he ↦
    ⟨Order64.priceL 2095104, Order64.priceK 2095104, Order64.winner r he⟩
  ord66 := fun r he ↦
    ⟨Order66.priceL 4192256, Order66.priceK 4192256, Order66.winner r he⟩
  ord68 := fun r he ↦
    ⟨Order68.priceL 4192256, Order68.priceK 4192256, Order68.winner r he⟩
  ord70 := fun r he ↦
    ⟨Order70.priceL 8384512, Order70.priceK 8384512, Order70.winner r he⟩
  ord72 := fun r he ↦
    ⟨Order72.priceL 16773120, Order72.priceK 16773120, Order72.winner r he⟩
  ord74 := fun r he ↦
    ⟨Order74.priceL 16773120, Order74.priceK 16773120, Order74.winner r he⟩
  ord76 := fun r he ↦
    ⟨Order76.priceL 33546240, Order76.priceK 33546240, Order76.winner r he⟩
  ord78 := fun r he ↦
    ⟨Order78.priceL 67100672, Order78.priceK 67100672, Order78.winner r he⟩
  ord80 := fun r he ↦
    ⟨Order80.priceL 67100672, Order80.priceK 67100672, Order80.winner r he⟩
  ord82 := fun r he ↦
    ⟨Order82.priceL 134201344, Order82.priceK 134201344, Order82.winner r he⟩
  ord84 := fun r he ↦
    ⟨Order84.priceL 268419072, Order84.priceK 268419072, Order84.winner r he⟩
  ord86 := fun r he ↦
    ⟨Order86.priceL 268419072, Order86.priceK 268419072, Order86.winner r he⟩
  ord88 := fun r he ↦
    ⟨Order88.priceL 536838144, Order88.priceK 536838144, Order88.winner r he⟩
  ord90 := fun r he ↦
    ⟨Order90.priceL 1073709056, Order90.priceK 1073709056, Order90.winner r he⟩
  ord92 := fun r he ↦
    ⟨Order92.priceL 1073709056, Order92.priceK 1073709056, Order92.winner r he⟩
  ord94 := fun r he ↦
    ⟨Order94.priceL 2147418112, Order94.priceK 2147418112, Order94.winner r he⟩
  ord96 := fun r he ↦
    ⟨Order96.priceL 4294901760, Order96.priceK 4294901760, Order96.winner r he⟩
  ord98 := fun r he ↦
    ⟨Order98.priceL 4294901760, Order98.priceK 4294901760, Order98.winner r he⟩
  ord100 := fun r he ↦
    ⟨Order100.priceL 8589803520, Order100.priceK 8589803520, Order100.winner r he⟩
  ord102 := fun r he ↦
    ⟨Order102.priceL 17179738112, Order102.priceK 17179738112, Order102.winner r he⟩
  ord104 := fun r he ↦
    ⟨Order104.priceL 17179738112, Order104.priceK 17179738112, Order104.winner r he⟩
  ord106 := fun r he ↦
    ⟨Order106.priceL 34359476224, Order106.priceK 34359476224, Order106.winner r he⟩
  ord108 := fun r he ↦
    ⟨Order108.priceL 68719214592, Order108.priceK 68719214592, Order108.winner r he⟩
  ord110 := fun r he ↦
    ⟨Order110.priceL 68719214592, Order110.priceK 68719214592, Order110.winner r he⟩
  ord112 := fun r he ↦
    ⟨Order112.priceL 137438429184, Order112.priceK 137438429184, Order112.winner r he⟩
  ord114 := fun r he ↦
    ⟨Order114.priceL 274877382656, Order114.priceK 274877382656, Order114.winner r he⟩
  ord116 := fun r he ↦
    ⟨Order116.priceL 274877382656, Order116.priceK 274877382656, Order116.winner r he⟩
  ord118 := fun r he ↦
    ⟨Order118.priceL 549754765312, Order118.priceK 549754765312, Order118.winner r he⟩
  ord120 := fun r he ↦
    ⟨Order120.priceL 1099510579200, Order120.priceK 1099510579200, Order120.winner r he⟩
  ord122 := fun r he ↦
    ⟨Order122.priceL 1099510579200, Order122.priceK 1099510579200, Order122.winner r he⟩
  ord124 := fun r he ↦
    ⟨Order124.priceL 2199021158400, Order124.priceK 2199021158400, Order124.winner r he⟩
  ord126 := fun r he ↦
    ⟨Order126.priceL 4398044413952, Order126.priceK 4398044413952, Order126.winner r he⟩

end Erdos1045.Secant.Replay
