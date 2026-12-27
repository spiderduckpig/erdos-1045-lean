module

public import Diameter.MatrixBounds
public import Diameter.SecantMatrixLink
import Diameter.BuildGroup0014

@[expose] public section

namespace Erdos1045.SecantMatrix.Enclosure

variable {m : ℕ} [NeZero m]

/-- Interval formula for the half-sum of the successive center differences. -/
def centerBox (i : Fin m) (b : Bool) : Row (Coord (2*m)) :=
  rowScale (QI.point (1/2)) (component (Secant.slot i + 1) (Secant.slot i) b +
    component (Secant.slot i + 1 + Word.half m) (Secant.slot i + Word.half m) b)

theorem covers_centerBox (i : Fin m) (b : Bool) :
    CoversRow (centerBox i b) (Secant.centerRow i b) := by
  have h : (QI.point (1/2)).Holds (1/2) := by norm_num [QI.Holds, QI.point]
  exact CoversRow.smul h ((covers_component _ _ _).add (covers_component _ _ _))

/-- Construct the four measurement rows from the two frames. -/
def frameRows (W : Fin (2*m) → CQI) (U : Fin m → CQI) (E : QI) :
    RowBoxes m (Coord (2*m)) where
  R i := rowScale ((-(W (Secant.slot i)).re).scale (1/2))
      (component (Secant.slot i) (Secant.slot i + Word.half m) false) -
    rowScale ((W (Secant.slot i)).im.scale (1/2))
      (component (Secant.slot i) (Secant.slot i + Word.half m) true)
  T i := rowScale ((-(W (Secant.slot i)).im).scale (1/2))
      (component (Secant.slot i) (Secant.slot i + Word.half m) false) +
    rowScale ((W (Secant.slot i)).re.scale (1/2))
      (component (Secant.slot i) (Secant.slot i + Word.half m) true)
  Q i := rowScale ((U i).re / E) (centerBox i false) +
    rowScale ((U i).im / E) (centerBox i true)
  P i := rowScale (-(U i).im / E) (centerBox i false) +
    rowScale ((U i).re / E) (centerBox i true)

variable {W Z : Fin (2*m) → CQI} {U : Fin m → CQI} {E : QI}
    {w z : Fin (2*m) → ℂ} {u : Fin m → ℂ} {ε : ℝ}

theorem frameRows_hold (hw : ∀ i, (W i).Holds (w i)) (hu : ∀ i, (U i).Holds (u i))
    (he : E.Holds ε) (hne : E.Away) : (frameRows W U E).Holds (Secant.rows w u ε) := by
  constructor
  · intro i
    exact (CoversRow.smul (holds_half (hw (Secant.slot i)).1.neg)
      (covers_component (Secant.slot i) (Secant.slot i + Word.half m) false)).sub
      (CoversRow.smul (holds_half (hw (Secant.slot i)).2)
        (covers_component (Secant.slot i) (Secant.slot i + Word.half m) true))
  · intro i
    exact (CoversRow.smul (holds_half (hw (Secant.slot i)).2.neg)
      (covers_component (Secant.slot i) (Secant.slot i + Word.half m) false)).add
      (CoversRow.smul (holds_half (hw (Secant.slot i)).1)
        (covers_component (Secant.slot i) (Secant.slot i + Word.half m) true))
  · intro i
    exact (CoversRow.smul ((hu i).1.div he hne) (covers_centerBox i false)).add
      (CoversRow.smul ((hu i).2.div he hne) (covers_centerBox i true))
  · intro i
    exact (CoversRow.smul ((hu i).2.neg.div he hne) (covers_centerBox i false)).add
      (CoversRow.smul ((hu i).1.div he hne) (covers_centerBox i true))

def middle (Z : Fin (2*m) → CQI) (j : Fin (2*m)) : CQI :=
  let d := Z j + Z (j + Word.half m)
  ⟨d.re.scale (1/2), d.im.scale (1/2)⟩

theorem middle_holds (hz : ∀ i, (Z i).Holds (z i)) (j : Fin (2*m)) :
    (middle Z j).Holds (Secant.center z j) := by
  have h := (hz j).add (hz (j + Word.half m))
  rw [Secant.center, CQI.Holds, Complex.div_ofNat_re, Complex.div_ofNat_im]
  exact ⟨holds_half h.1, holds_half h.2⟩

def tangentialShift (U : Fin m → CQI) (E : QI) (Z : Fin (2*m) → CQI) : Row (Fin m) :=
  fun i => (((middle Z (Secant.slot i + 1) - middle Z (Secant.slot i)) * (U i).conj).im / E)

theorem tangentialShift_holds (hu : ∀ i, (U i).Holds (u i)) (he : E.Holds ε)
    (hne : E.Away) (hz : ∀ i, (Z i).Holds (z i)) :
    CoversRow (tangentialShift U E Z) (Secant.transverse u ε z) := by
  intro i
  rw [Secant.transverse, Secant.increment, Complex.div_ofReal_im]
  exact (((middle_holds hz _).sub (middle_holds hz _)).mul (hu i).conj).2.div he hne

end Erdos1045.SecantMatrix.Enclosure
