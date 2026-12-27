module

public import Diameter.MatrixJoint30Part02
import Diameter.BuildGroup0164

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order30

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem enclosedThrough71 : test Frame30.values 15 centers 0 71 = true := by
  have h50 : test Frame30.values 15 centers 0 50 = true := enclosedThrough50
  have r50 : test Frame30.values 15 centers 50 8 = true := by
    have u50 : test Frame30.values 15 centers 50 3 = true := by decide +kernel
    have u53 : test Frame30.values 15 centers 53 3 = true := by decide +kernel
    have u56 : test Frame30.values 15 centers 56 2 = true := by decide +kernel
    have v6 : test Frame30.values 15 centers 50 6 = true :=
      join (a := 50) (b := 3) (c := 3) u50 u53
    have v8 : test Frame30.values 15 centers 50 8 = true :=
      join (a := 50) (b := 6) (c := 2) v6 u56
    exact v8
  have h58 : test Frame30.values 15 centers 0 58 = true :=
    join (a := 0) (b := 50) (c := 8) h50 r50
  have r58 : test Frame30.values 15 centers 58 7 = true := by
    have u58 : test Frame30.values 15 centers 58 3 = true := by decide +kernel
    have u61 : test Frame30.values 15 centers 61 2 = true := by decide +kernel
    have u63 : test Frame30.values 15 centers 63 2 = true := by decide +kernel
    have v5 : test Frame30.values 15 centers 58 5 = true :=
      join (a := 58) (b := 3) (c := 2) u58 u61
    have v7 : test Frame30.values 15 centers 58 7 = true :=
      join (a := 58) (b := 5) (c := 2) v5 u63
    exact v7
  have h65 : test Frame30.values 15 centers 0 65 = true :=
    join (a := 0) (b := 58) (c := 7) h58 r58
  have r65 : test Frame30.values 15 centers 65 6 = true := by
    have u65 : test Frame30.values 15 centers 65 2 = true := by decide +kernel
    have u67 : test Frame30.values 15 centers 67 2 = true := by decide +kernel
    have u69 : test Frame30.values 15 centers 69 2 = true := by decide +kernel
    have v4 : test Frame30.values 15 centers 65 4 = true :=
      join (a := 65) (b := 2) (c := 2) u65 u67
    have v6 : test Frame30.values 15 centers 65 6 = true :=
      join (a := 65) (b := 4) (c := 2) v4 u69
    exact v6
  have h71 : test Frame30.values 15 centers 0 71 = true :=
    join (a := 0) (b := 65) (c := 6) h65 r65
  exact h71

end Erdos1045.SecantMatrix.Joint.Order30
