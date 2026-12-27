module

public import Diameter.MatrixLoser16Direct
import Diameter.MatrixLoser16Word12

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser16

set_option maxHeartbeats 30000000
set_option maxRecDepth 16000

private theorem rowsA : directRows 20 0 16 = true := by decide +kernel
private theorem rowsB : directRows 20 16 7 = true := by decide +kernel
private theorem rowsC : directRows 20 23 5 = true := by decide +kernel
private theorem rowsD : directRows 20 28 4 = true := by decide +kernel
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
