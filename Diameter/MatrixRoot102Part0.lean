module

public import Diameter.MatrixRoot102Input
import Diameter.BuildGroup0209

@[expose] public section

namespace Erdos1045.SecantMatrix.Root102

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 12 = true := by decide +kernel

private theorem r12 : block 12 11 = true := by decide +kernel

private theorem r23 : block 23 9 = true := by decide +kernel

private theorem r32 : block 32 8 = true := by decide +kernel

private theorem r40 : block 40 6 = true := by decide +kernel

private theorem r46 : block 46 6 = true := by decide +kernel

private theorem r52 : block 52 6 = true := by decide +kernel

private theorem r58 : block 58 6 = true := by decide +kernel

private theorem r64 : block 64 5 = true := by decide +kernel

private theorem r69 : block 69 5 = true := by decide +kernel

private theorem r74 : block 74 5 = true := by decide +kernel

private theorem r79 : block 79 5 = true := by decide +kernel

private theorem r84 : block 84 5 = true := by decide +kernel

private theorem r89 : block 89 4 = true := by decide +kernel

private theorem r93 : block 93 4 = true := by decide +kernel

private theorem r97 : block 97 4 = true := by decide +kernel

theorem part0 : block 0 101 = true := by
  have h23 : block 0 23 = true :=
    Fixed.scan_join (a := 0) (b := 12) (c := 11) r0 r12
  have h32 : block 0 32 = true :=
    Fixed.scan_join (a := 0) (b := 23) (c := 9) h23 r23
  have h40 : block 0 40 = true :=
    Fixed.scan_join (a := 0) (b := 32) (c := 8) h32 r32
  have h46 : block 0 46 = true :=
    Fixed.scan_join (a := 0) (b := 40) (c := 6) h40 r40
  have h52 : block 0 52 = true :=
    Fixed.scan_join (a := 0) (b := 46) (c := 6) h46 r46
  have h58 : block 0 58 = true :=
    Fixed.scan_join (a := 0) (b := 52) (c := 6) h52 r52
  have h64 : block 0 64 = true :=
    Fixed.scan_join (a := 0) (b := 58) (c := 6) h58 r58
  have h69 : block 0 69 = true :=
    Fixed.scan_join (a := 0) (b := 64) (c := 5) h64 r64
  have h74 : block 0 74 = true :=
    Fixed.scan_join (a := 0) (b := 69) (c := 5) h69 r69
  have h79 : block 0 79 = true :=
    Fixed.scan_join (a := 0) (b := 74) (c := 5) h74 r74
  have h84 : block 0 84 = true :=
    Fixed.scan_join (a := 0) (b := 79) (c := 5) h79 r79
  have h89 : block 0 89 = true :=
    Fixed.scan_join (a := 0) (b := 84) (c := 5) h84 r84
  have h93 : block 0 93 = true :=
    Fixed.scan_join (a := 0) (b := 89) (c := 4) h89 r89
  have h97 : block 0 97 = true :=
    Fixed.scan_join (a := 0) (b := 93) (c := 4) h93 r93
  have h101 : block 0 101 = true :=
    Fixed.scan_join (a := 0) (b := 97) (c := 4) h97 r97
  exact h101

end Erdos1045.SecantMatrix.Root102
