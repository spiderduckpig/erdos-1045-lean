module

public import Diameter.SmallCatalog10
public import Diameter.SmallAnchor10
public import Diameter.SmallCert10R0
public import Diameter.SmallCert10R1
public import Diameter.SmallCert10R2
public import Diameter.SmallCert10R4
public import Diameter.SmallCert10R8
public import Diameter.SmallCert10R3
public import Diameter.SmallCert10R5
public import Diameter.SmallCert10R9
public import Diameter.SmallCert10R11
public import Diameter.SmallCert10R6
public import Diameter.SmallCert10R7
public import Diameter.SmallCert10R10
public import Diameter.SmallCert10R12
public import Diameter.SmallCert10R17
public import Diameter.SmallCert10R15
public import Diameter.SmallCert10R19
public import Diameter.SmallCert10R24
public import Diameter.SmallCert10R13
public import Diameter.SmallCert10R18
public import Diameter.SmallCert10R16
public import Diameter.SmallCert10R20
public import Diameter.SmallCert10R25
public import Diameter.SmallCert10R22
public import Diameter.SmallCert10R26
public import Diameter.SmallCert10R28
public import Diameter.SmallCert10R14
public import Diameter.SmallCert10R21
public import Diameter.SmallCert10R23
public import Diameter.SmallCert10R27
public import Diameter.SmallCert10R29
public import Diameter.SmallCert10R31
public import Diameter.SmallCert10R32
import Diameter.BuildGroup0438

@[expose] public section

noncomputable section

namespace Erdos1045

open Sine Stationary Stationary.Order10

namespace Small

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem checked10 : Catalog10 where
  r0 := Cert10R0.exclude
  r1 := Cert10R1.exclude
  r2 := Cert10R2.exclude
  r4 := Cert10R4.exclude
  r8 := Cert10R8.exclude
  r3 := Cert10R3.exclude
  r5 := Cert10R5.exclude
  r9 := Cert10R9.exclude
  r11 := Cert10R11.exclude
  r6 := Cert10R6.exclude
  r7 := Cert10R7.exclude
  r10 := Cert10R10.exclude
  r12 := Cert10R12.exclude
  r17 := Cert10R17.exclude
  r15 := Cert10R15.exclude
  r19 := Cert10R19.exclude
  r24 := Cert10R24.exclude
  r13 := Cert10R13.exclude
  r18 := Cert10R18.exclude
  r16 := Cert10R16.exclude
  r20 := Cert10R20.exclude
  r25 := Cert10R25.exclude
  r22 := Cert10R22.exclude
  r26 := Cert10R26.exclude
  r28 := Cert10R28.exclude
  r14 := Cert10R14.exclude
  r21 := Cert10R21.exclude
  r23 := Cert10R23.exclude
  r27 := Cert10R27.exclude
  r29 := Cert10R29.exclude
  r30 := Cert10R30.winner
  r31 := Cert10R31.exclude
  r32 := Cert10R32.exclude

end Small

theorem matched_ten {z : Fin 10 → ℂ} (hz : Optimal z) : Small.Matches z (points root) :=
  Small.checked10.matched hz

theorem optimal_ten : Optimal (points root) := Small.checked10.optimal

theorem M_ten : M 10 = Δ (points root) := Small.checked10.value

theorem M_ten_bounds :
    (target : ℝ) < Real.log (M 10 / (10:ℝ)^10) ∧
    Real.log (M 10 / (10:ℝ)^10) < (target : ℝ) + 1/10^20 := Small.checked10.bounds

end Erdos1045
