module

public import Diameter.MatrixFastPoly
public import Diameter.MatrixFrameData

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed.Fast

open Enclosure

variable {m : ℕ} [NeZero m]

def stationary (B : PairData (2*m) (Fin (2*m))) (w : Fin (2*m) → Bool)
    (S : SectorBoxes m) (V : RowBoxes m (Coord (2*m))) : FTable (Coord (2*m)) :=
  hom B w + Sparse.correction (Sparse.flat m) (2*m) S V -
    Sparse.gauge (Sparse.flat m).idx (Sparse.axisBox (2*m) false) (Sparse.axisBox (2*m) true) V.T

def exclusion (B : PairData (2*m) (Fin (2*m))) (w : Fin (2*m) → Bool) (gap : QI)
    (S : SectorBoxes m) (V : RowBoxes m (Coord (2*m))) (q : Row (Fin m)) :
    FTable (Option (Coord (2*m))) :=
  poly B w gap + Sparse.correction (Sparse.flat m).shift (2*m) S (V.shift q) -
    Sparse.gauge (Sparse.flat m).shift.idx (rowAffine (QI.point 0) (Sparse.axisBox (2*m) false))
      (rowAffine (QI.point 0) (Sparse.axisBox (2*m) true)) (V.shift q).T

variable {B : PairData (2*m) (Fin (2*m))} {D : SectorData m} {S : SectorBoxes m}
    {V : RowBoxes m (Coord (2*m))} {U : Rows m (Coord (2*m))} {z : Fin (2*m) → ℂ}
    {L K : Fin (2*m) → Fin (2*m) → ℝ} {lam : Fin (2*m) → ℝ} {q : Row (Fin m)}
    {p : Fin m → ℝ} {gap : QI} {t : ℝ} {C : ℕ → ℕ → ℤ}

theorem valid_stationary (w : Fin (2*m) → Bool) (hB : B.Holds z L K lam) (hs : Safe B)
    (hS : S.Holds D) (hV : V.Holds U) (hr : Sparse.Supported (Sparse.flat m) U) :
    Valid (stationary B w S V) (stationaryMatrix z L K (Word.endpoints w) lam D U) := by
  rw [Sym.stationary_eq]
  exact ((valid_hom hB hs w).add (Sparse.valid_correction _ hS hV hr)).sub
    (Sparse.valid_gauge (Sparse.axisBox_holds false) (Sparse.axisBox_holds true) hV.T hr.T)

theorem valid_exclusion (w : Fin (2*m) → Bool) (hB : B.Holds z L K lam) (hs : Safe B)
    (hS : S.Holds D) (hV : V.Holds U) (hr : Sparse.Supported (Sparse.flat m) U) (hp : CoversRow q p)
    (hg : gap.Holds (Real.log (Δ z) - t)) :
    Valid (exclusion B w gap S V q)
      (exclusionMatrix z L K (Word.endpoints w) lam t D U p) := by
  rw [Sym.exclusion_eq]
  exact ((valid_poly w hB hs hg).add (Sparse.valid_correction _ hS (hV.shift hp) (hr.shift p))).sub
    (Sparse.valid_gauge (CoversRow.affine point_zero (Sparse.axisBox_holds false))
      (CoversRow.affine point_zero (Sparse.axisBox_holds true)) (hV.shift hp).T (hr.shift p).T)

theorem stationary_negative (hC : VerifiedGrid (2*(2*m)) C)
    (w : Fin (2*m) → Bool) (hB : B.Holds z L K lam) (hs : Safe B) (hS : S.Holds D)
    (hV : V.Holds U) (hr : Sparse.Supported (Sparse.flat m) U)
    (h : scan (plain (stationary B w S V)) C 0 (2*(2*m)) = true) :
    NegDef (stationaryMatrix z L K (Word.endpoints w) lam D U) := by
  apply hC.negative (e := order (2*m)) (symmetrize_symm _)
  exact (valid_stationary w hB hs hS hV hr).plain_onGrid h

theorem exclusion_negative {g : ℚ} (hC : VerifiedGrid (2*(2*m)+1) C)
    (w : Fin (2*m) → Bool) (hB : B.Holds z L K lam) (hs : Safe B) (hS : S.Holds D)
    (hV : V.Holds U) (hr : Sparse.Supported (Sparse.flat m) U) (hp : CoversRow q p)
    (hg : Real.log (Δ z) - t ≤ g)
    (h : scan (extended (exclusion B w (QI.point g) S V q)) C 0 (2*(2*m)+1) = true) :
    NegDef (exclusionMatrix z L K (Word.endpoints w) lam t D U p) := by
  have ht : Real.log (Δ z) - g ≤ t := by linarith only [hg]
  have hg' : (QI.point g).Holds (Real.log (Δ z) - (Real.log (Δ z) - g)) := by
    rw [sub_sub_cancel]
    exact QI.holds_point _
  apply exclusion_mono ht
  apply hC.negative (e := affineOrder (2*m)) (symmetrize_symm _)
  exact (valid_exclusion w hB hs hS hV hr hp hg').extended_onGrid h

end Erdos1045.SecantMatrix.Fixed.Fast
