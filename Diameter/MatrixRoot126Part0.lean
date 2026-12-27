module

public import Diameter.MatrixRoot126Input
import Diameter.BuildGroup0141

@[expose] public section

namespace Erdos1045.SecantMatrix.Root126

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 10 = true := by decide +kernel

private theorem r10 : block 10 8 = true := by decide +kernel

private theorem r18 : block 18 8 = true := by decide +kernel

private theorem r26 : block 26 7 = true := by decide +kernel

private theorem r33 : block 33 7 = true := by decide +kernel

private theorem r40 : block 40 6 = true := by decide +kernel

private theorem r46 : block 46 6 = true := by decide +kernel

private theorem r52 : block 52 6 = true := by decide +kernel

private theorem r58 : block 58 5 = true := by decide +kernel

private theorem r63 : block 63 5 = true := by decide +kernel

private theorem r68 : block 68 4 = true := by decide +kernel

private theorem r72 : block 72 4 = true := by decide +kernel

private theorem r76 : block 76 5 = true := by decide +kernel

private theorem r81 : block 81 4 = true := by decide +kernel

private theorem r85 : block 85 4 = true := by decide +kernel

private theorem r89 : block 89 4 = true := by decide +kernel

private theorem r93 : block 93 4 = true := by decide +kernel

private theorem r97 : block 97 4 = true := by decide +kernel

private theorem r101 : block 101 4 = true := by decide +kernel

private theorem r105 : block 105 4 = true := by decide +kernel

private theorem r109 : block 109 3 = true := by decide +kernel

private theorem r112 : block 112 3 = true := by decide +kernel

private theorem r115 : block 115 3 = true := by decide +kernel

private theorem r118 : block 118 3 = true := by decide +kernel

private theorem r121 : block 121 3 = true := by decide +kernel

private theorem r124 : block 124 3 = true := by decide +kernel

private theorem r127 : block 127 3 = true := by decide +kernel

theorem part0 : block 0 130 = true := by
  have h18 : block 0 18 = true :=
    Fixed.scan_join (a := 0) (b := 10) (c := 8) r0 r10
  have h26 : block 0 26 = true :=
    Fixed.scan_join (a := 0) (b := 18) (c := 8) h18 r18
  have h33 : block 0 33 = true :=
    Fixed.scan_join (a := 0) (b := 26) (c := 7) h26 r26
  have h40 : block 0 40 = true :=
    Fixed.scan_join (a := 0) (b := 33) (c := 7) h33 r33
  have h46 : block 0 46 = true :=
    Fixed.scan_join (a := 0) (b := 40) (c := 6) h40 r40
  have h52 : block 0 52 = true :=
    Fixed.scan_join (a := 0) (b := 46) (c := 6) h46 r46
  have h58 : block 0 58 = true :=
    Fixed.scan_join (a := 0) (b := 52) (c := 6) h52 r52
  have h63 : block 0 63 = true :=
    Fixed.scan_join (a := 0) (b := 58) (c := 5) h58 r58
  have h68 : block 0 68 = true :=
    Fixed.scan_join (a := 0) (b := 63) (c := 5) h63 r63
  have h72 : block 0 72 = true :=
    Fixed.scan_join (a := 0) (b := 68) (c := 4) h68 r68
  have h76 : block 0 76 = true :=
    Fixed.scan_join (a := 0) (b := 72) (c := 4) h72 r72
  have h81 : block 0 81 = true :=
    Fixed.scan_join (a := 0) (b := 76) (c := 5) h76 r76
  have h85 : block 0 85 = true :=
    Fixed.scan_join (a := 0) (b := 81) (c := 4) h81 r81
  have h89 : block 0 89 = true :=
    Fixed.scan_join (a := 0) (b := 85) (c := 4) h85 r85
  have h93 : block 0 93 = true :=
    Fixed.scan_join (a := 0) (b := 89) (c := 4) h89 r89
  have h97 : block 0 97 = true :=
    Fixed.scan_join (a := 0) (b := 93) (c := 4) h93 r93
  have h101 : block 0 101 = true :=
    Fixed.scan_join (a := 0) (b := 97) (c := 4) h97 r97
  have h105 : block 0 105 = true :=
    Fixed.scan_join (a := 0) (b := 101) (c := 4) h101 r101
  have h109 : block 0 109 = true :=
    Fixed.scan_join (a := 0) (b := 105) (c := 4) h105 r105
  have h112 : block 0 112 = true :=
    Fixed.scan_join (a := 0) (b := 109) (c := 3) h109 r109
  have h115 : block 0 115 = true :=
    Fixed.scan_join (a := 0) (b := 112) (c := 3) h112 r112
  have h118 : block 0 118 = true :=
    Fixed.scan_join (a := 0) (b := 115) (c := 3) h115 r115
  have h121 : block 0 121 = true :=
    Fixed.scan_join (a := 0) (b := 118) (c := 3) h118 r118
  have h124 : block 0 124 = true :=
    Fixed.scan_join (a := 0) (b := 121) (c := 3) h121 r121
  have h127 : block 0 127 = true :=
    Fixed.scan_join (a := 0) (b := 124) (c := 3) h124 r124
  have h130 : block 0 130 = true :=
    Fixed.scan_join (a := 0) (b := 127) (c := 3) h127 r127
  exact h130

end Erdos1045.SecantMatrix.Root126
