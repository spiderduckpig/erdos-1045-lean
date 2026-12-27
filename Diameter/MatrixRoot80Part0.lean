module

public import Diameter.MatrixRoot80Input
import Diameter.BuildGroup0292

@[expose] public section

namespace Erdos1045.SecantMatrix.Root80

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 14 = true := by decide +kernel

private theorem r14 : block 14 10 = true := by decide +kernel

private theorem r24 : block 24 10 = true := by decide +kernel

private theorem r34 : block 34 8 = true := by decide +kernel

private theorem r42 : block 42 8 = true := by decide +kernel

private theorem r50 : block 50 6 = true := by decide +kernel

private theorem r56 : block 56 6 = true := by decide +kernel

private theorem r62 : block 62 6 = true := by decide +kernel

private theorem r68 : block 68 6 = true := by decide +kernel

private theorem r74 : block 74 5 = true := by decide +kernel

private theorem r79 : block 79 5 = true := by decide +kernel

private theorem r84 : block 84 4 = true := by decide +kernel

private theorem r88 : block 88 4 = true := by decide +kernel

private theorem r92 : block 92 4 = true := by decide +kernel

private theorem r96 : block 96 4 = true := by decide +kernel

private theorem r100 : block 100 4 = true := by decide +kernel

private theorem r104 : block 104 4 = true := by decide +kernel

private theorem r108 : block 108 4 = true := by decide +kernel

private theorem r112 : block 112 4 = true := by decide +kernel

theorem part0 : block 0 116 = true := by
  have h24 : block 0 24 = true :=
    Fixed.scan_join (a := 0) (b := 14) (c := 10) r0 r14
  have h34 : block 0 34 = true :=
    Fixed.scan_join (a := 0) (b := 24) (c := 10) h24 r24
  have h42 : block 0 42 = true :=
    Fixed.scan_join (a := 0) (b := 34) (c := 8) h34 r34
  have h50 : block 0 50 = true :=
    Fixed.scan_join (a := 0) (b := 42) (c := 8) h42 r42
  have h56 : block 0 56 = true :=
    Fixed.scan_join (a := 0) (b := 50) (c := 6) h50 r50
  have h62 : block 0 62 = true :=
    Fixed.scan_join (a := 0) (b := 56) (c := 6) h56 r56
  have h68 : block 0 68 = true :=
    Fixed.scan_join (a := 0) (b := 62) (c := 6) h62 r62
  have h74 : block 0 74 = true :=
    Fixed.scan_join (a := 0) (b := 68) (c := 6) h68 r68
  have h79 : block 0 79 = true :=
    Fixed.scan_join (a := 0) (b := 74) (c := 5) h74 r74
  have h84 : block 0 84 = true :=
    Fixed.scan_join (a := 0) (b := 79) (c := 5) h79 r79
  have h88 : block 0 88 = true :=
    Fixed.scan_join (a := 0) (b := 84) (c := 4) h84 r84
  have h92 : block 0 92 = true :=
    Fixed.scan_join (a := 0) (b := 88) (c := 4) h88 r88
  have h96 : block 0 96 = true :=
    Fixed.scan_join (a := 0) (b := 92) (c := 4) h92 r92
  have h100 : block 0 100 = true :=
    Fixed.scan_join (a := 0) (b := 96) (c := 4) h96 r96
  have h104 : block 0 104 = true :=
    Fixed.scan_join (a := 0) (b := 100) (c := 4) h100 r100
  have h108 : block 0 108 = true :=
    Fixed.scan_join (a := 0) (b := 104) (c := 4) h104 r104
  have h112 : block 0 112 = true :=
    Fixed.scan_join (a := 0) (b := 108) (c := 4) h108 r108
  have h116 : block 0 116 = true :=
    Fixed.scan_join (a := 0) (b := 112) (c := 4) h112 r112
  exact h116

end Erdos1045.SecantMatrix.Root80
