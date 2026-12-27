module

public import Diameter.MatrixLoser16Direct
import Diameter.BuildGroup0327

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser16

set_option maxHeartbeats 30000000
set_option maxRecDepth 16000

private theorem rowsA : directRows 20 0 16 = true := by
  have u0 : directRows 20 0 10 = true := by decide +kernel
  have u10 : directRows 20 10 6 = true := by decide +kernel
  have v16 : directRows 20 0 16 = true :=
    Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
  exact v16
private theorem rowsB : directRows 20 16 7 = true := by
  have u16 : directRows 20 16 4 = true := by decide +kernel
  have u20 : directRows 20 20 3 = true := by decide +kernel
  have v7 : directRows 20 16 7 = true :=
    Fixed.scan_join (a := 16) (b := 4) (c := 3) u16 u20
  exact v7
private theorem rowsC : directRows 20 23 5 = true := by
  have u23 : directRows 20 23 3 = true := by decide +kernel
  have u26 : directRows 20 26 2 = true := by decide +kernel
  have v5 : directRows 20 23 5 = true :=
    Fixed.scan_join (a := 23) (b := 3) (c := 2) u23 u26
  exact v5
private theorem rowsD : directRows 20 28 4 = true := by
  have u28 : directRows 20 28 2 = true := by decide +kernel
  have u30 : directRows 20 30 2 = true := by decide +kernel
  have v4 : directRows 20 28 4 = true :=
    Fixed.scan_join (a := 28) (b := 2) (c := 2) u28 u30
  exact v4
private theorem rowsE : directRows 20 32 1 = true := by decide +kernel

theorem checked20 : directRows 20 0 33 = true := by
  have h₁ : directRows 20 0 23 = true :=
    Fixed.scan_join (a := 0) (b := 16) (c := 7) rowsA rowsB
  have h₂ : directRows 20 23 9 = true :=
    Fixed.scan_join (a := 23) (b := 5) (c := 4) rowsC rowsD
  have h₃ : directRows 20 23 10 = true :=
    Fixed.scan_join (a := 23) (b := 9) (c := 1) h₂ rowsE
  exact Fixed.scan_join (a := 0) (b := 23) (c := 10) h₁ h₃

end Erdos1045.SecantMatrix.Loser16
