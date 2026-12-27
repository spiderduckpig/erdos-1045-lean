module

public import Diameter.MatrixLoser16Word12
import Diameter.BuildGroup0124

@[expose] public section

namespace Erdos1045.SecantMatrix.Loser16

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem checked36 : directRows 36 0 33 = true := by
  have first : directRows 36 0 23 = true := by
    have u0 : directRows 36 0 10 = true := by decide +kernel
    have u10 : directRows 36 10 6 = true := by decide +kernel
    have u16 : directRows 36 16 4 = true := by decide +kernel
    have u20 : directRows 36 20 3 = true := by decide +kernel
    have v16 : directRows 36 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v20 : directRows 36 0 20 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 4) v16 u16
    have v23 : directRows 36 0 23 = true :=
      Fixed.scan_join (a := 0) (b := 20) (c := 3) v20 u20
    exact v23
  have last : directRows 36 23 10 = true := by
    have u23 : directRows 36 23 4 = true := by decide +kernel
    have u27 : directRows 36 27 3 = true := by decide +kernel
    have u30 : directRows 36 30 3 = true := by decide +kernel
    have v7 : directRows 36 23 7 = true :=
      Fixed.scan_join (a := 23) (b := 4) (c := 3) u23 u27
    have v10 : directRows 36 23 10 = true :=
      Fixed.scan_join (a := 23) (b := 7) (c := 3) v7 u30
    exact v10
  exact Fixed.scan_join (a := 0) (b := 23) (c := 10) first last

theorem checked42 : directRows 42 0 33 = true := by
  have first : directRows 42 0 23 = true := by
    have u0 : directRows 42 0 10 = true := by decide +kernel
    have u10 : directRows 42 10 6 = true := by decide +kernel
    have u16 : directRows 42 16 4 = true := by decide +kernel
    have u20 : directRows 42 20 3 = true := by decide +kernel
    have v16 : directRows 42 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v20 : directRows 42 0 20 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 4) v16 u16
    have v23 : directRows 42 0 23 = true :=
      Fixed.scan_join (a := 0) (b := 20) (c := 3) v20 u20
    exact v23
  have last : directRows 42 23 10 = true := by
    have u23 : directRows 42 23 4 = true := by decide +kernel
    have u27 : directRows 42 27 3 = true := by decide +kernel
    have u30 : directRows 42 30 3 = true := by decide +kernel
    have v7 : directRows 42 23 7 = true :=
      Fixed.scan_join (a := 23) (b := 4) (c := 3) u23 u27
    have v10 : directRows 42 23 10 = true :=
      Fixed.scan_join (a := 23) (b := 7) (c := 3) v7 u30
    exact v10
  exact Fixed.scan_join (a := 0) (b := 23) (c := 10) first last

theorem checked8 : directRows 8 0 33 = true := by
  have first : directRows 8 0 23 = true := by
    have u0 : directRows 8 0 10 = true := by decide +kernel
    have u10 : directRows 8 10 6 = true := by decide +kernel
    have u16 : directRows 8 16 4 = true := by decide +kernel
    have u20 : directRows 8 20 3 = true := by decide +kernel
    have v16 : directRows 8 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v20 : directRows 8 0 20 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 4) v16 u16
    have v23 : directRows 8 0 23 = true :=
      Fixed.scan_join (a := 0) (b := 20) (c := 3) v20 u20
    exact v23
  have last : directRows 8 23 10 = true := by
    have u23 : directRows 8 23 4 = true := by decide +kernel
    have u27 : directRows 8 27 3 = true := by decide +kernel
    have u30 : directRows 8 30 3 = true := by decide +kernel
    have v7 : directRows 8 23 7 = true :=
      Fixed.scan_join (a := 23) (b := 4) (c := 3) u23 u27
    have v10 : directRows 8 23 10 = true :=
      Fixed.scan_join (a := 23) (b := 7) (c := 3) v7 u30
    exact v10
  exact Fixed.scan_join (a := 0) (b := 23) (c := 10) first last

theorem checked18 : directRows 18 0 33 = true := by
  have first : directRows 18 0 23 = true := by
    have u0 : directRows 18 0 10 = true := by decide +kernel
    have u10 : directRows 18 10 6 = true := by decide +kernel
    have u16 : directRows 18 16 4 = true := by decide +kernel
    have u20 : directRows 18 20 3 = true := by decide +kernel
    have v16 : directRows 18 0 16 = true :=
      Fixed.scan_join (a := 0) (b := 10) (c := 6) u0 u10
    have v20 : directRows 18 0 20 = true :=
      Fixed.scan_join (a := 0) (b := 16) (c := 4) v16 u16
    have v23 : directRows 18 0 23 = true :=
      Fixed.scan_join (a := 0) (b := 20) (c := 3) v20 u20
    exact v23
  have last : directRows 18 23 10 = true := by
    have u23 : directRows 18 23 4 = true := by decide +kernel
    have u27 : directRows 18 27 3 = true := by decide +kernel
    have u30 : directRows 18 30 3 = true := by decide +kernel
    have v7 : directRows 18 23 7 = true :=
      Fixed.scan_join (a := 23) (b := 4) (c := 3) u23 u27
    have v10 : directRows 18 23 10 = true :=
      Fixed.scan_join (a := 23) (b := 7) (c := 3) v7 u30
    exact v10
  exact Fixed.scan_join (a := 0) (b := 23) (c := 10) first last

end Erdos1045.SecantMatrix.Loser16
