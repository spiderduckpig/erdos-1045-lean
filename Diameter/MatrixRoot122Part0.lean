module

public import Diameter.MatrixRoot122Input
import Diameter.BuildGroup0146

@[expose] public section

namespace Erdos1045.SecantMatrix.Root122

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 11 = true := by decide +kernel

private theorem r11 : block 11 9 = true := by decide +kernel

private theorem r20 : block 20 8 = true := by decide +kernel

private theorem r28 : block 28 7 = true := by decide +kernel

private theorem r35 : block 35 7 = true := by decide +kernel

private theorem r42 : block 42 6 = true := by decide +kernel

private theorem r48 : block 48 6 = true := by decide +kernel

private theorem r54 : block 54 5 = true := by decide +kernel

private theorem r59 : block 59 5 = true := by decide +kernel

private theorem r64 : block 64 5 = true := by decide +kernel

private theorem r69 : block 69 5 = true := by decide +kernel

private theorem r74 : block 74 4 = true := by decide +kernel

private theorem r78 : block 78 5 = true := by decide +kernel

private theorem r83 : block 83 4 = true := by decide +kernel

private theorem r87 : block 87 4 = true := by decide +kernel

private theorem r91 : block 91 4 = true := by decide +kernel

private theorem r95 : block 95 4 = true := by decide +kernel

private theorem r99 : block 99 4 = true := by decide +kernel

private theorem r103 : block 103 4 = true := by decide +kernel

private theorem r107 : block 107 4 = true := by decide +kernel

private theorem r111 : block 111 3 = true := by decide +kernel

private theorem r114 : block 114 3 = true := by decide +kernel

private theorem r117 : block 117 3 = true := by decide +kernel

private theorem r120 : block 120 3 = true := by decide +kernel

theorem part0 : block 0 123 = true := by
  have h20 : block 0 20 = true :=
    Fixed.scan_join (a := 0) (b := 11) (c := 9) r0 r11
  have h28 : block 0 28 = true :=
    Fixed.scan_join (a := 0) (b := 20) (c := 8) h20 r20
  have h35 : block 0 35 = true :=
    Fixed.scan_join (a := 0) (b := 28) (c := 7) h28 r28
  have h42 : block 0 42 = true :=
    Fixed.scan_join (a := 0) (b := 35) (c := 7) h35 r35
  have h48 : block 0 48 = true :=
    Fixed.scan_join (a := 0) (b := 42) (c := 6) h42 r42
  have h54 : block 0 54 = true :=
    Fixed.scan_join (a := 0) (b := 48) (c := 6) h48 r48
  have h59 : block 0 59 = true :=
    Fixed.scan_join (a := 0) (b := 54) (c := 5) h54 r54
  have h64 : block 0 64 = true :=
    Fixed.scan_join (a := 0) (b := 59) (c := 5) h59 r59
  have h69 : block 0 69 = true :=
    Fixed.scan_join (a := 0) (b := 64) (c := 5) h64 r64
  have h74 : block 0 74 = true :=
    Fixed.scan_join (a := 0) (b := 69) (c := 5) h69 r69
  have h78 : block 0 78 = true :=
    Fixed.scan_join (a := 0) (b := 74) (c := 4) h74 r74
  have h83 : block 0 83 = true :=
    Fixed.scan_join (a := 0) (b := 78) (c := 5) h78 r78
  have h87 : block 0 87 = true :=
    Fixed.scan_join (a := 0) (b := 83) (c := 4) h83 r83
  have h91 : block 0 91 = true :=
    Fixed.scan_join (a := 0) (b := 87) (c := 4) h87 r87
  have h95 : block 0 95 = true :=
    Fixed.scan_join (a := 0) (b := 91) (c := 4) h91 r91
  have h99 : block 0 99 = true :=
    Fixed.scan_join (a := 0) (b := 95) (c := 4) h95 r95
  have h103 : block 0 103 = true :=
    Fixed.scan_join (a := 0) (b := 99) (c := 4) h99 r99
  have h107 : block 0 107 = true :=
    Fixed.scan_join (a := 0) (b := 103) (c := 4) h103 r103
  have h111 : block 0 111 = true :=
    Fixed.scan_join (a := 0) (b := 107) (c := 4) h107 r107
  have h114 : block 0 114 = true :=
    Fixed.scan_join (a := 0) (b := 111) (c := 3) h111 r111
  have h117 : block 0 117 = true :=
    Fixed.scan_join (a := 0) (b := 114) (c := 3) h114 r114
  have h120 : block 0 120 = true :=
    Fixed.scan_join (a := 0) (b := 117) (c := 3) h117 r117
  have h123 : block 0 123 = true :=
    Fixed.scan_join (a := 0) (b := 120) (c := 3) h120 r120
  exact h123

end Erdos1045.SecantMatrix.Root122
