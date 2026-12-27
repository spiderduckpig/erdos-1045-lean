module

public import Diameter.MatrixRoot68Input
import Diameter.BuildGroup0341

@[expose] public section

namespace Erdos1045.SecantMatrix.Root68

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r92 : block 92 4 = true := by decide +kernel

private theorem r96 : block 96 5 = true := by decide +kernel

private theorem r101 : block 101 4 = true := by decide +kernel

private theorem r105 : block 105 4 = true := by decide +kernel

private theorem r109 : block 109 4 = true := by decide +kernel

private theorem r113 : block 113 4 = true := by decide +kernel

private theorem r117 : block 117 4 = true := by decide +kernel

private theorem r121 : block 121 4 = true := by decide +kernel

private theorem r125 : block 125 4 = true := by decide +kernel

private theorem r129 : block 129 4 = true := by decide +kernel

private theorem r133 : block 133 3 = true := by decide +kernel

theorem part1 : block 92 44 = true := by
  have h9 : block 92 9 = true :=
    Fixed.scan_join (a := 92) (b := 4) (c := 5) r92 r96
  have h13 : block 92 13 = true :=
    Fixed.scan_join (a := 92) (b := 9) (c := 4) h9 r101
  have h17 : block 92 17 = true :=
    Fixed.scan_join (a := 92) (b := 13) (c := 4) h13 r105
  have h21 : block 92 21 = true :=
    Fixed.scan_join (a := 92) (b := 17) (c := 4) h17 r109
  have h25 : block 92 25 = true :=
    Fixed.scan_join (a := 92) (b := 21) (c := 4) h21 r113
  have h29 : block 92 29 = true :=
    Fixed.scan_join (a := 92) (b := 25) (c := 4) h25 r117
  have h33 : block 92 33 = true :=
    Fixed.scan_join (a := 92) (b := 29) (c := 4) h29 r121
  have h37 : block 92 37 = true :=
    Fixed.scan_join (a := 92) (b := 33) (c := 4) h33 r125
  have h41 : block 92 41 = true :=
    Fixed.scan_join (a := 92) (b := 37) (c := 4) h37 r129
  have h44 : block 92 44 = true :=
    Fixed.scan_join (a := 92) (b := 41) (c := 3) h41 r133
  exact h44

end Erdos1045.SecantMatrix.Root68
