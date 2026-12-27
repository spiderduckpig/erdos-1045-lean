module

public import Diameter.MatrixRoot94Input
import Diameter.BuildGroup0226

@[expose] public section

namespace Erdos1045.SecantMatrix.Root94

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 14 = true := by decide +kernel

private theorem r14 : block 14 10 = true := by decide +kernel

private theorem r24 : block 24 8 = true := by decide +kernel

private theorem r32 : block 32 8 = true := by decide +kernel

private theorem r40 : block 40 7 = true := by decide +kernel

private theorem r47 : block 47 7 = true := by decide +kernel

private theorem r54 : block 54 6 = true := by decide +kernel

private theorem r60 : block 60 6 = true := by decide +kernel

private theorem r66 : block 66 5 = true := by decide +kernel

private theorem r71 : block 71 5 = true := by decide +kernel

private theorem r76 : block 76 5 = true := by decide +kernel

private theorem r81 : block 81 5 = true := by decide +kernel

private theorem r86 : block 86 4 = true := by decide +kernel

private theorem r90 : block 90 4 = true := by decide +kernel

private theorem r94 : block 94 4 = true := by decide +kernel

private theorem r98 : block 98 4 = true := by decide +kernel

private theorem r102 : block 102 4 = true := by decide +kernel

private theorem r106 : block 106 4 = true := by decide +kernel

private theorem r110 : block 110 4 = true := by decide +kernel

private theorem r114 : block 114 4 = true := by decide +kernel

private theorem r118 : block 118 4 = true := by decide +kernel

private theorem r122 : block 122 3 = true := by decide +kernel

private theorem r125 : block 125 3 = true := by decide +kernel

private theorem r128 : block 128 3 = true := by decide +kernel

private theorem r131 : block 131 3 = true := by decide +kernel

private theorem r134 : block 134 2 = true := by decide +kernel

theorem part0 : block 0 136 = true := by
  have h24 : block 0 24 = true :=
    Fixed.scan_join (a := 0) (b := 14) (c := 10) r0 r14
  have h32 : block 0 32 = true :=
    Fixed.scan_join (a := 0) (b := 24) (c := 8) h24 r24
  have h40 : block 0 40 = true :=
    Fixed.scan_join (a := 0) (b := 32) (c := 8) h32 r32
  have h47 : block 0 47 = true :=
    Fixed.scan_join (a := 0) (b := 40) (c := 7) h40 r40
  have h54 : block 0 54 = true :=
    Fixed.scan_join (a := 0) (b := 47) (c := 7) h47 r47
  have h60 : block 0 60 = true :=
    Fixed.scan_join (a := 0) (b := 54) (c := 6) h54 r54
  have h66 : block 0 66 = true :=
    Fixed.scan_join (a := 0) (b := 60) (c := 6) h60 r60
  have h71 : block 0 71 = true :=
    Fixed.scan_join (a := 0) (b := 66) (c := 5) h66 r66
  have h76 : block 0 76 = true :=
    Fixed.scan_join (a := 0) (b := 71) (c := 5) h71 r71
  have h81 : block 0 81 = true :=
    Fixed.scan_join (a := 0) (b := 76) (c := 5) h76 r76
  have h86 : block 0 86 = true :=
    Fixed.scan_join (a := 0) (b := 81) (c := 5) h81 r81
  have h90 : block 0 90 = true :=
    Fixed.scan_join (a := 0) (b := 86) (c := 4) h86 r86
  have h94 : block 0 94 = true :=
    Fixed.scan_join (a := 0) (b := 90) (c := 4) h90 r90
  have h98 : block 0 98 = true :=
    Fixed.scan_join (a := 0) (b := 94) (c := 4) h94 r94
  have h102 : block 0 102 = true :=
    Fixed.scan_join (a := 0) (b := 98) (c := 4) h98 r98
  have h106 : block 0 106 = true :=
    Fixed.scan_join (a := 0) (b := 102) (c := 4) h102 r102
  have h110 : block 0 110 = true :=
    Fixed.scan_join (a := 0) (b := 106) (c := 4) h106 r106
  have h114 : block 0 114 = true :=
    Fixed.scan_join (a := 0) (b := 110) (c := 4) h110 r110
  have h118 : block 0 118 = true :=
    Fixed.scan_join (a := 0) (b := 114) (c := 4) h114 r114
  have h122 : block 0 122 = true :=
    Fixed.scan_join (a := 0) (b := 118) (c := 4) h118 r118
  have h125 : block 0 125 = true :=
    Fixed.scan_join (a := 0) (b := 122) (c := 3) h122 r122
  have h128 : block 0 128 = true :=
    Fixed.scan_join (a := 0) (b := 125) (c := 3) h125 r125
  have h131 : block 0 131 = true :=
    Fixed.scan_join (a := 0) (b := 128) (c := 3) h128 r128
  have h134 : block 0 134 = true :=
    Fixed.scan_join (a := 0) (b := 131) (c := 3) h131 r131
  have h136 : block 0 136 = true :=
    Fixed.scan_join (a := 0) (b := 134) (c := 2) h134 r134
  exact h136

end Erdos1045.SecantMatrix.Root94
