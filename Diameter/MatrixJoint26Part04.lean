module

public import Diameter.MatrixJoint26Part03

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint.Order26

set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem enclosedThrough87 : test Frame26.values 13 centers 0 87 = true := by
  have h71 : test Frame26.values 13 centers 0 71 = true := enclosedThrough71
  have r71 : test Frame26.values 13 centers 71 6 = true := by decide +kernel
  have h77 : test Frame26.values 13 centers 0 77 = true :=
    join (a := 0) (b := 71) (c := 6) h71 r71
  have r77 : test Frame26.values 13 centers 77 5 = true := by decide +kernel
  have h82 : test Frame26.values 13 centers 0 82 = true :=
    join (a := 0) (b := 77) (c := 5) h77 r77
  have r82 : test Frame26.values 13 centers 82 5 = true := by decide +kernel
  have h87 : test Frame26.values 13 centers 0 87 = true :=
    join (a := 0) (b := 82) (c := 5) h82 r82
  exact h87

end Erdos1045.SecantMatrix.Joint.Order26
