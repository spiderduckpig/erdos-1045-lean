module

public import Diameter.MatrixLoser16Direct
import Diameter.BuildGroup0092

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser16

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem checked44 : directRows 44 0 33 = true := by
  have first : directRows 44 0 23 = true := by
    have u0 : directRows 44 0 10 = true := by decide +kernel
    have u10 : directRows 44 10 6 = true := by decide +kernel
    have u16 : directRows 44 16 4 = true := by decide +kernel
    have u20 : directRows 44 20 3 = true := by decide +kernel
    have v16 : directRows 44 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v20 : directRows 44 0 20 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 4) v16 u16
    have v23 : directRows 44 0 23 = true :=
      Fixed.scan_join (a := 0) (b := 20) (c := 3) v20 u20
    exact v23
  have last : directRows 44 23 10 = true := by
    have u23 : directRows 44 23 4 = true := by decide +kernel
    have u27 : directRows 44 27 3 = true := by decide +kernel
    have u30 : directRows 44 30 3 = true := by decide +kernel
    have v7 : directRows 44 23 7 = true :=
      Fixed.scan_join (a := 23) (b := 4) (c := 3) u23 u27
    have v10 : directRows 44 23 10 = true :=
      Fixed.scan_join (a := 23) (b := 7) (c := 3) v7 u30
    exact v10
  exact Fixed.scan_join (a := 0) (b := 23) (c := 10) first last

end Erdos1045.SecantMatrix.Loser16
