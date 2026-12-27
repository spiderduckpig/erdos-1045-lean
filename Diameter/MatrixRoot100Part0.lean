module

public import Diameter.MatrixRoot100Input
import Diameter.BuildGroup0215

@[expose] public section

namespace Erdos1045.SecantMatrix.Root100

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 12 = true := by decide +kernel

private theorem r12 : block 12 10 = true := by decide +kernel

private theorem r22 : block 22 8 = true := by decide +kernel

private theorem r30 : block 30 8 = true := by decide +kernel

private theorem r38 : block 38 7 = true := by decide +kernel

private theorem r45 : block 45 7 = true := by decide +kernel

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
  have h22 : block 0 22 = true :=
    Fixed.scan_join (a := 0) (b := 12) (c := 10) r0 r12
  have h30 : block 0 30 = true :=
    Fixed.scan_join (a := 0) (b := 22) (c := 8) h22 r22
  have h38 : block 0 38 = true :=
    Fixed.scan_join (a := 0) (b := 30) (c := 8) h30 r30
  have h45 : block 0 45 = true :=
    Fixed.scan_join (a := 0) (b := 38) (c := 7) h38 r38
  have h52 : block 0 52 = true :=
    Fixed.scan_join (a := 0) (b := 45) (c := 7) h45 r45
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

end Erdos1045.SecantMatrix.Root100
