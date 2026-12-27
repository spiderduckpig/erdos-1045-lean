module

public import Diameter.SmallCatalog8
public import Diameter.SmallAnchor8
public import Diameter.SmallEightFirstBound
public import Diameter.SmallCert8R1
public import Diameter.SmallCert8R2
public import Diameter.SmallCert8R3
public import Diameter.SmallCert8R5
public import Diameter.SmallCert8R4
public import Diameter.SmallCert8R6
public import Diameter.SmallCert8R7
public import Diameter.SmallCert8R9
public import Diameter.SmallCert8R10

@[expose] public section

noncomputable section

namespace Erdos1045

open Sine Stationary Stationary.Order8

namespace Small

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem checked8 : Catalog8 where
  r0 := EightFirst.exclude
  r1 := Cert8R1.exclude
  r2 := Cert8R2.exclude
  r3 := Cert8R3.exclude
  r5 := Cert8R5.exclude
  r4 := Cert8R4.exclude
  r6 := Cert8R6.exclude
  r7 := Cert8R7.exclude
  r8 := Cert8R8.winner
  r9 := Cert8R9.exclude
  r10 := Cert8R10.exclude

end Small

theorem matched_eight {z : Fin 8 → ℂ} (hz : Optimal z) : Small.Matches z (points root) :=
  Small.checked8.matched hz

theorem optimal_eight : Optimal (points root) := Small.checked8.optimal

theorem M_eight : M 8 = Δ (points root) := Small.checked8.value

theorem M_eight_bounds :
    (target : ℝ) < Real.log (M 8 / (8:ℝ)^8) ∧
    Real.log (M 8 / (8:ℝ)^8) < (target : ℝ) + 1/10^20 := Small.checked8.bounds

end Erdos1045
