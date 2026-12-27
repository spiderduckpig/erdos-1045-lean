module

public import Diameter.MatrixRoot66Input
import Diameter.BuildGroup0345

@[expose] public section

namespace Erdos1045.SecantMatrix.Root66

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r92 : block 92 4 = true := by decide +kernel

private theorem r96 : block 96 4 = true := by decide +kernel

private theorem r100 : block 100 4 = true := by decide +kernel

private theorem r104 : block 104 4 = true := by decide +kernel

private theorem r108 : block 108 4 = true := by decide +kernel

private theorem r112 : block 112 4 = true := by decide +kernel

private theorem r116 : block 116 4 = true := by decide +kernel

private theorem r120 : block 120 4 = true := by decide +kernel

private theorem r124 : block 124 4 = true := by decide +kernel

private theorem r128 : block 128 4 = true := by decide +kernel

theorem part1 : block 92 40 = true := by
  have h8 : block 92 8 = true :=
    Fixed.scan_join (a := 92) (b := 4) (c := 4) r92 r96
  have h12 : block 92 12 = true :=
    Fixed.scan_join (a := 92) (b := 8) (c := 4) h8 r100
  have h16 : block 92 16 = true :=
    Fixed.scan_join (a := 92) (b := 12) (c := 4) h12 r104
  have h20 : block 92 20 = true :=
    Fixed.scan_join (a := 92) (b := 16) (c := 4) h16 r108
  have h24 : block 92 24 = true :=
    Fixed.scan_join (a := 92) (b := 20) (c := 4) h20 r112
  have h28 : block 92 28 = true :=
    Fixed.scan_join (a := 92) (b := 24) (c := 4) h24 r116
  have h32 : block 92 32 = true :=
    Fixed.scan_join (a := 92) (b := 28) (c := 4) h28 r120
  have h36 : block 92 36 = true :=
    Fixed.scan_join (a := 92) (b := 32) (c := 4) h32 r124
  have h40 : block 92 40 = true :=
    Fixed.scan_join (a := 92) (b := 36) (c := 4) h36 r128
  exact h40

end Erdos1045.SecantMatrix.Root66
