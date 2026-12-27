module

public import Diameter.MatrixPackedReplay
public import Diameter.MatrixRoot62
public import Diameter.SecantReplay48
public import Diameter.SecantRows

/-!
# Replaying the comparison test at order 62
-/

@[expose] public section

namespace Erdos1045.SecantMatrix.Root62

open Secant.Replay

theorem certified : data.certify centers = true :=
  Balanced.Input.certify_of_packed (X := data) (C := centers)
    Frame62.checked ready mild factor checked

theorem comparison :
    data62.compare (Stationary.Proposal.choose 31 (by decide) (by decide)) = true := by
  have ht : (GridAngle.table (2*31)).tau = Secant.Order62.tau := by decide +kernel
  have hd : (GridAngle.table (2*31)).delta = Secant.Order62.delta := by decide +kernel
  refine Data.compare_of_checks (by decide +kernel) (by decide +kernel)
    Secant.Order62.basis Secant.Order62.prices_checked ?_
  rw [Data.input, ht, hd, Stationary.Proposal.center_62]
  exact certified

theorem compares : Compares (m := 31) Stationary.Order62.center :=
  Data.compares (a := data62) (p := Stationary.Proposal.choose 31 (by decide) (by decide))
    (by decide) comparison

end Erdos1045.SecantMatrix.Root62
