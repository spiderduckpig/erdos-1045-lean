module

public import Diameter.ProjectionJointSector

/-!
# Rational enclosures of the common sector coefficients
-/

@[expose] public section

namespace Erdos1045.SecantMatrix.Joint

open Secant.Joint (ticks scaled)
open Enclosure

variable {m : ℕ} [NeZero m] {F : FrameData}

def SectorReady (m : ℕ) : Prop :=
  (Regular.parameters m 40 (GridAngle.table (2*m)).tau (GridAngle.table (2*m)).delta 0 0).Safe m 40

instance (m : ℕ) : Decidable (SectorReady m) := by unfold SectorReady; infer_instance

def coeffBox (F : FrameData) (m : ℕ) [NeZero m] : SectorBoxes m :=
  F.sector (Regular.coefficients (fun _ => false) 40
    (GridAngle.table (2*m)).tau (GridAngle.table (2*m)).delta 0 0)

theorem coeffBox_holds (hf : F.Good m 40) (hr : SectorReady m) :
    (coeffBox F m).Holds (data m) := by
  have h := hf.sector (Regular.coefficients_hold (fun _ => false) 40
    (GridAngle.table (2*m)).tau (GridAngle.table (2*m)).delta 0 0 hr)
  simpa only [coeffBox, data, Rat.cast_zero] using h

def scaledRat (x : ℕ) : ℚ := (x : ℚ) / 10^12

theorem cast_scaledRat (x : ℕ) : (scaledRat x : ℝ) = scaled x := by
  simp [scaledRat,scaled]

def priceBoxes (n : ℚ) (B : SectorBoxes m) (c d q : ℚ) : Weights QI where
  t := QI.point (2*0.6*n) * B.ρ.sq + QI.point (2/n*c*n^2/0.4) * B.α.sq - QI.point (n-1)
  r := QI.point (-(2*0.6*n)-(n-1))
  dr := QI.point (2/n*c/0.03) * B.χ.sq
  p := QI.point (2/n*c/0.57) * B.χ.sq
  q := QI.point (2/n*(q-d))
  dt := QI.point (2/n*(c*d/(c-d)))
  f := QI.point (2/n*(q^2/(c-d)+q))
  mix := QI.point (-(2/n*q))

structure PricesHold (B : Weights QI) (w : Weights ℝ) : Prop where
  t : B.t.Holds w.t
  r : B.r.Holds w.r
  dr : B.dr.Holds w.dr
  p : B.p.Holds w.p
  q : B.q.Holds w.q
  dt : B.dt.Holds w.dt
  f : B.f.Holds w.f
  mix : B.mix.Holds w.mix

omit [NeZero m] in
theorem priceBoxes_holds (n c d q : ℚ) {B : SectorBoxes m} {D : SectorData m} (h : B.Holds D) :
    PricesHold (priceBoxes n B c d q) (prices n D.ρ D.χ D.α c d q) := by
  constructor
  · apply QI.Holds.sub
    · apply QI.Holds.add
      · exact QI.Holds.mul (by norm_num [QI.Holds, QI.point]) h.rho.sq
      · exact QI.Holds.mul (by norm_num [QI.Holds, QI.point]) h.alpha.sq
    · norm_num [QI.Holds, QI.point]
  · norm_num [prices, priceBoxes, QI.Holds, QI.point]
  · exact QI.Holds.mul (by norm_num [QI.Holds, QI.point]) h.chi.sq
  · exact QI.Holds.mul (by norm_num [QI.Holds, QI.point]) h.chi.sq
  · norm_num [prices, priceBoxes, QI.Holds, QI.point]
  · norm_num [prices, priceBoxes, QI.Holds, QI.point]
  · norm_num [prices, priceBoxes, QI.Holds, QI.point]
  · norm_num [prices, priceBoxes, QI.Holds, QI.point]

def jointBoxes (F : FrameData) (m : ℕ) [NeZero m] : Weights QI :=
  priceBoxes (2*m) (coeffBox F m)
    (scaledRat (ticks m).c) (scaledRat (ticks m).d) (scaledRat (ticks m).q)

theorem jointBoxes_holds (hf : F.Good m 40) (hr : SectorReady m) :
    PricesHold (jointBoxes F m) (jointPrices m) := by
  have hw := priceBoxes_holds (2*m) (scaledRat (ticks m).c) (scaledRat (ticks m).d)
    (scaledRat (ticks m).q) (coeffBox_holds hf hr)
  simpa only [jointBoxes,jointPrices,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,cast_scaledRat]
    using hw

end Erdos1045.SecantMatrix.Joint
