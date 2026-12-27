module

public import Diameter.MatrixLoser16Word44
import Diameter.BuildGroup0125

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser16

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem checked10 : directRows 10 0 33 = true := by
  have first : directRows 10 0 23 = true := by
    have u0 : directRows 10 0 10 = true := by decide +kernel
    have u10 : directRows 10 10 6 = true := by decide +kernel
    have u16 : directRows 10 16 4 = true := by decide +kernel
    have u20 : directRows 10 20 3 = true := by decide +kernel
    have v16 : directRows 10 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v20 : directRows 10 0 20 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 4) v16 u16
    have v23 : directRows 10 0 23 = true :=
      Fixed.scan_join (a := 0) (b := 20) (c := 3) v20 u20
    exact v23
  have last : directRows 10 23 10 = true := by
    have u23 : directRows 10 23 4 = true := by decide +kernel
    have u27 : directRows 10 27 3 = true := by decide +kernel
    have u30 : directRows 10 30 3 = true := by decide +kernel
    have v7 : directRows 10 23 7 = true :=
      Fixed.scan_join (a := 23) (b := 4) (c := 3) u23 u27
    have v10 : directRows 10 23 10 = true :=
      Fixed.scan_join (a := 23) (b := 7) (c := 3) v7 u30
    exact v10
  exact Fixed.scan_join (a := 0) (b := 23) (c := 10) first last

theorem checked4 : directRows 4 0 33 = true := by
  have first : directRows 4 0 23 = true := by
    have u0 : directRows 4 0 10 = true := by decide +kernel
    have u10 : directRows 4 10 6 = true := by decide +kernel
    have u16 : directRows 4 16 4 = true := by decide +kernel
    have u20 : directRows 4 20 3 = true := by decide +kernel
    have v16 : directRows 4 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v20 : directRows 4 0 20 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 4) v16 u16
    have v23 : directRows 4 0 23 = true :=
      Fixed.scan_join (a := 0) (b := 20) (c := 3) v20 u20
    exact v23
  have last : directRows 4 23 10 = true := by
    have u23 : directRows 4 23 4 = true := by decide +kernel
    have u27 : directRows 4 27 3 = true := by decide +kernel
    have u30 : directRows 4 30 3 = true := by decide +kernel
    have v7 : directRows 4 23 7 = true :=
      Fixed.scan_join (a := 23) (b := 4) (c := 3) u23 u27
    have v10 : directRows 4 23 10 = true :=
      Fixed.scan_join (a := 23) (b := 7) (c := 3) v7 u30
    exact v10
  exact Fixed.scan_join (a := 0) (b := 23) (c := 10) first last

theorem checked2 : directRows 2 0 33 = true := by
  have first : directRows 2 0 23 = true := by
    have u0 : directRows 2 0 10 = true := by decide +kernel
    have u10 : directRows 2 10 6 = true := by decide +kernel
    have u16 : directRows 2 16 4 = true := by decide +kernel
    have u20 : directRows 2 20 3 = true := by decide +kernel
    have v16 : directRows 2 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v20 : directRows 2 0 20 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 4) v16 u16
    have v23 : directRows 2 0 23 = true :=
      Fixed.scan_join (a := 0) (b := 20) (c := 3) v20 u20
    exact v23
  have last : directRows 2 23 10 = true := by
    have u23 : directRows 2 23 4 = true := by decide +kernel
    have u27 : directRows 2 27 3 = true := by decide +kernel
    have u30 : directRows 2 30 3 = true := by decide +kernel
    have v7 : directRows 2 23 7 = true :=
      Fixed.scan_join (a := 23) (b := 4) (c := 3) u23 u27
    have v10 : directRows 2 23 10 = true :=
      Fixed.scan_join (a := 23) (b := 7) (c := 3) v7 u30
    exact v10
  exact Fixed.scan_join (a := 0) (b := 23) (c := 10) first last

theorem checked0 : directRows 0 0 33 = true := by
  have first : directRows 0 0 23 = true := by
    have u0 : directRows 0 0 10 = true := by decide +kernel
    have u10 : directRows 0 10 6 = true := by decide +kernel
    have u16 : directRows 0 16 4 = true := by decide +kernel
    have u20 : directRows 0 20 3 = true := by decide +kernel
    have v16 : directRows 0 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v20 : directRows 0 0 20 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 4) v16 u16
    have v23 : directRows 0 0 23 = true :=
      Fixed.scan_join (a := 0) (b := 20) (c := 3) v20 u20
    exact v23
  have last : directRows 0 23 10 = true := by
    have u23 : directRows 0 23 4 = true := by decide +kernel
    have u27 : directRows 0 27 3 = true := by decide +kernel
    have u30 : directRows 0 30 3 = true := by decide +kernel
    have v7 : directRows 0 23 7 = true :=
      Fixed.scan_join (a := 23) (b := 4) (c := 3) u23 u27
    have v10 : directRows 0 23 10 = true :=
      Fixed.scan_join (a := 23) (b := 7) (c := 3) v7 u30
    exact v10
  exact Fixed.scan_join (a := 0) (b := 23) (c := 10) first last

end Erdos1045.SecantMatrix.Loser16
