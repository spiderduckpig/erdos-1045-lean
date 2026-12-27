module

public import Diameter.MatrixRoot124Input
import Diameter.BuildGroup0148

@[expose] public section

namespace Erdos1045.SecantMatrix.Root124

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 10 = true := by decide +kernel

private theorem r10 : block 10 8 = true := by decide +kernel

private theorem r18 : block 18 8 = true := by decide +kernel

private theorem r26 : block 26 6 = true := by decide +kernel

private theorem r32 : block 32 6 = true := by decide +kernel

private theorem r38 : block 38 6 = true := by decide +kernel

private theorem r44 : block 44 6 = true := by decide +kernel

private theorem r50 : block 50 6 = true := by decide +kernel

private theorem r56 : block 56 5 = true := by decide +kernel

private theorem r61 : block 61 5 = true := by decide +kernel

private theorem r66 : block 66 5 = true := by decide +kernel

private theorem r71 : block 71 5 = true := by decide +kernel

private theorem r76 : block 76 4 = true := by decide +kernel

private theorem r80 : block 80 4 = true := by decide +kernel

private theorem r84 : block 84 4 = true := by decide +kernel

private theorem r88 : block 88 4 = true := by decide +kernel

private theorem r92 : block 92 4 = true := by decide +kernel

private theorem r96 : block 96 4 = true := by decide +kernel

private theorem r100 : block 100 4 = true := by decide +kernel

private theorem r104 : block 104 4 = true := by decide +kernel

private theorem r108 : block 108 3 = true := by decide +kernel

private theorem r111 : block 111 3 = true := by decide +kernel

private theorem r114 : block 114 3 = true := by decide +kernel

private theorem r117 : block 117 3 = true := by decide +kernel

private theorem r120 : block 120 3 = true := by decide +kernel

theorem part0 : block 0 123 = true := by
  have h18 : block 0 18 = true :=
    Fixed.scan_join (a := 0) (b := 10) (c := 8) r0 r10
  have h26 : block 0 26 = true :=
    Fixed.scan_join (a := 0) (b := 18) (c := 8) h18 r18
  have h32 : block 0 32 = true :=
    Fixed.scan_join (a := 0) (b := 26) (c := 6) h26 r26
  have h38 : block 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 32) (c := 6) h32 r32
  have h44 : block 0 44 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 6) h38 r38
  have h50 : block 0 50 = true :=
    Fixed.scan_join (a := 0) (b := 44) (c := 6) h44 r44
  have h56 : block 0 56 = true :=
    Fixed.scan_join (a := 0) (b := 50) (c := 6) h50 r50
  have h61 : block 0 61 = true :=
    Fixed.scan_join (a := 0) (b := 56) (c := 5) h56 r56
  have h66 : block 0 66 = true :=
    Fixed.scan_join (a := 0) (b := 61) (c := 5) h61 r61
  have h71 : block 0 71 = true :=
    Fixed.scan_join (a := 0) (b := 66) (c := 5) h66 r66
  have h76 : block 0 76 = true :=
    Fixed.scan_join (a := 0) (b := 71) (c := 5) h71 r71
  have h80 : block 0 80 = true :=
    Fixed.scan_join (a := 0) (b := 76) (c := 4) h76 r76
  have h84 : block 0 84 = true :=
    Fixed.scan_join (a := 0) (b := 80) (c := 4) h80 r80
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
  have h111 : block 0 111 = true :=
    Fixed.scan_join (a := 0) (b := 108) (c := 3) h108 r108
  have h114 : block 0 114 = true :=
    Fixed.scan_join (a := 0) (b := 111) (c := 3) h111 r111
  have h117 : block 0 117 = true :=
    Fixed.scan_join (a := 0) (b := 114) (c := 3) h114 r114
  have h120 : block 0 120 = true :=
    Fixed.scan_join (a := 0) (b := 117) (c := 3) h117 r117
  have h123 : block 0 123 = true :=
    Fixed.scan_join (a := 0) (b := 120) (c := 3) h120 r120
  exact h123

end Erdos1045.SecantMatrix.Root124
