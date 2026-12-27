module

public import Diameter.MatrixRoot16Rows00
public import Diameter.MatrixRoot16Rows08
public import Diameter.MatrixRoot16Rows16
public import Diameter.MatrixRoot16Rows22
public import Diameter.MatrixRoot16Rows27
import Diameter.BuildAfterWordFinal12

@[expose] public section

namespace Erdos1045.SecantMatrix.Root16

open Stationary.Order16
open Secant.Order16 (tau delta)

theorem checked : checkRows 0 32 = true := by
  have a : checkRows 0 16 = true :=
    Fixed.scan_join (a := 0) (b := 8) (c := 8) rows0 rows8
  have b : checkRows 16 11 = true :=
    Fixed.scan_join (a := 16) (b := 6) (c := 5) rows16 rows22
  have c : checkRows 16 16 = true :=
    Fixed.scan_join (a := 16) (b := 11) (c := 5) b rows27
  exact Fixed.scan_join (a := 0) (b := 16) (c := 16) a c

/-- The actual homogeneous comparison at the isolated order-sixteen root
is strictly negative on every nonzero displacement. -/
theorem negative :
    NegDef (Secant.winningMatrix (Word.canonical 8) root L K tau delta 0.02 0.10) :=
  negative_of_scan checked

end Erdos1045.SecantMatrix.Root16
