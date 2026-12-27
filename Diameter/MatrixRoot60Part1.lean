module

public import Diameter.MatrixRoot60Input

@[expose] public section

namespace Erdos1045.SecantMatrix.Root60

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r82 : block 82 5 = true := by decide +kernel

private theorem r87 : block 87 5 = true := by decide +kernel

private theorem r92 : block 92 4 = true := by decide +kernel

private theorem r96 : block 96 4 = true := by decide +kernel

private theorem r100 : block 100 4 = true := by decide +kernel

private theorem r104 : block 104 4 = true := by decide +kernel

private theorem r108 : block 108 4 = true := by decide +kernel

private theorem r112 : block 112 4 = true := by decide +kernel

private theorem r116 : block 116 4 = true := by decide +kernel

theorem part1 : block 82 38 = true := by
  have h10 : block 82 10 = true :=
    Fixed.scan_join (a := 82) (b := 5) (c := 5) r82 r87
  have h14 : block 82 14 = true :=
    Fixed.scan_join (a := 82) (b := 10) (c := 4) h10 r92
  have h18 : block 82 18 = true :=
    Fixed.scan_join (a := 82) (b := 14) (c := 4) h14 r96
  have h22 : block 82 22 = true :=
    Fixed.scan_join (a := 82) (b := 18) (c := 4) h18 r100
  have h26 : block 82 26 = true :=
    Fixed.scan_join (a := 82) (b := 22) (c := 4) h22 r104
  have h30 : block 82 30 = true :=
    Fixed.scan_join (a := 82) (b := 26) (c := 4) h26 r108
  have h34 : block 82 34 = true :=
    Fixed.scan_join (a := 82) (b := 30) (c := 4) h30 r112
  have h38 : block 82 38 = true :=
    Fixed.scan_join (a := 82) (b := 34) (c := 4) h34 r116
  exact h38

end Erdos1045.SecantMatrix.Root60
