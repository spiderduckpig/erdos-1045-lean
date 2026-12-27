module

public import Diameter.MatrixRoot120Input
import Diameter.BuildGroup0147

@[expose] public section

namespace Erdos1045.SecantMatrix.Root120

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r0 : block 0 10 = true := by decide +kernel

private theorem r10 : block 10 8 = true := by decide +kernel

private theorem r18 : block 18 8 = true := by decide +kernel

private theorem r26 : block 26 8 = true := by decide +kernel

private theorem r34 : block 34 6 = true := by decide +kernel

private theorem r40 : block 40 6 = true := by decide +kernel

private theorem r46 : block 46 6 = true := by decide +kernel

private theorem r52 : block 52 6 = true := by decide +kernel

private theorem r58 : block 58 5 = true := by decide +kernel

private theorem r63 : block 63 5 = true := by decide +kernel

private theorem r68 : block 68 5 = true := by decide +kernel

private theorem r73 : block 73 5 = true := by decide +kernel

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
  have h18 : block 0 18 = true :=
    Fixed.scan_join (a := 0) (b := 10) (c := 8) r0 r10
  have h26 : block 0 26 = true :=
    Fixed.scan_join (a := 0) (b := 18) (c := 8) h18 r18
  have h34 : block 0 34 = true :=
    Fixed.scan_join (a := 0) (b := 26) (c := 8) h26 r26
  have h40 : block 0 40 = true :=
    Fixed.scan_join (a := 0) (b := 34) (c := 6) h34 r34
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
  have h73 : block 0 73 = true :=
    Fixed.scan_join (a := 0) (b := 68) (c := 5) h68 r68
  have h78 : block 0 78 = true :=
    Fixed.scan_join (a := 0) (b := 73) (c := 5) h73 r73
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

end Erdos1045.SecantMatrix.Root120
