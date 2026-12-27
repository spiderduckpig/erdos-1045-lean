module

public import Diameter.MatrixSectorBounds

@[expose] public section

namespace Erdos1045.SecantMatrix.Enclosure

variable {m n : ℕ} [NeZero m] {ι : Type*} [Fintype ι]

/-- Interval evaluation of the homogeneous matrix from primitive coefficient boxes. -/
def stationaryTable (B : PairData n ι) (e : ι → Fin n × Fin n) (S : SectorBoxes m)
    (V : RowBoxes m (Coord n)) : Table (Coord n) :=
  tableSym (B.homogeneous e + correctionTable n S V -
    gaugeTable (translationRow n false) (translationRow n true) V.T)

/-- The inhomogeneous matrix also uses a reference log gap and a tangential shift. -/
def exclusionTable (B : PairData n ι) (e : ι → Fin n × Fin n) (gap : QI)
    (S : SectorBoxes m) (V : RowBoxes m (Coord n)) (q : Row (Fin m)) :
    Table (Option (Coord n)) :=
  tableSym (B.polynomial e gap + correctionTable n S (V.shift q) -
    gaugeTable (rowAffine (QI.point 0) (translationRow n false))
      (rowAffine (QI.point 0) (translationRow n true)) (V.shift q).T)

variable {z₀ z : Fin n → ℂ} {L K : Fin n → Fin n → ℝ}
    {e : ι → Fin n × Fin n} {lam : ι → ℝ} {t : ℝ} {D : SectorData m}
    {U : Rows m (Coord n)} {p : Fin m → ℝ}
    {B : PairData n ι} {S : SectorBoxes m} {V : RowBoxes m (Coord n)}
    {q : Row (Fin m)} {gap : QI}

theorem covers_stationary (e : ι → Fin n × Fin n) (hB : B.Holds z₀ L K lam)
    (hS : S.Holds D) (hV : V.Holds U) :
    Covers (stationaryTable B e S V) (stationaryMatrix z₀ L K e lam D U) :=
  (((hB.homogeneous e).add (covers_correction n hS hV)).sub
    (covers_gauge (covers_translation false) (covers_translation true) hV.T)).symm

theorem covers_exclusion (e : ι → Fin n × Fin n) (hB : B.Holds z₀ L K lam)
    (hS : S.Holds D) (hV : V.Holds U) (hp : CoversRow q p)
    (hgap : gap.Holds (Real.log (Δ z₀) - t)) :
    Covers (exclusionTable B e gap S V q) (exclusionMatrix z₀ L K e lam t D U p) :=
  (((hB.polynomial e hgap).add (covers_correction n hS (hV.shift hp))).sub
    (covers_gauge (CoversRow.affine point_zero (covers_translation false))
      (CoversRow.affine point_zero (covers_translation true)) (hV.shift hp).T)).symm

/-- A finite calculation of rational intervals and an integer grid suffice for
the strict log comparison. No bounds on the assembled real entries are required. -/
theorem exclude {C : ℕ → ℕ → ℤ} (h : VerifiedGrid (2*n+1) C)
    (hB : B.Holds z₀ L K lam) (hS : S.Holds D) (hV : V.Holds U)
    (hp : CoversRow q p) (hgap : gap.Holds (Real.log (Δ z₀) - t))
    (hfit : FitsGrid (affineOrder n) C (exclusionTable B e gap S V q))
    (h₀ : Function.Injective z₀) (hz : Function.Injective z)
    (hb : Secant.Bounds z₀ z L K) (hc : Secant.Contacts z e)
    (hs : 0 ≤ slack D U p (z - z₀)) (hg : penalty U (z - z₀) = 0) :
    Real.log (Δ z) < t :=
  h.exclude ((covers_exclusion e hB hS hV hp hgap).onGrid hfit) h₀ hz hb hc hs hg

theorem unique {C : ℕ → ℕ → ℤ} (h : VerifiedGrid (2*n) C)
    (hB : B.Holds z₀ L K lam) (hS : S.Holds D) (hV : V.Holds U)
    (hfit : FitsGrid (order n) C (stationaryTable B e S V))
    (h₀ : Function.Injective z₀) (hz : Function.Injective z)
    (hb : Secant.Bounds z₀ z L K) (hc₀ : Secant.Contacts z₀ e) (hc : Secant.Contacts z e)
    (hlin : Secant.linear z₀ (z - z₀) = Secant.contactLinear z₀ (z - z₀) e lam)
    (hs : 0 ≤ slack D U 0 (z - z₀)) (hg : penalty U (z - z₀) = 0)
    (hge : Real.log (Δ z₀) ≤ Real.log (Δ z)) : z = z₀ :=
  h.unique ((covers_stationary e hB hS hV).onGrid hfit) h₀ hz hb hc₀ hc hlin hs hg hge

end Erdos1045.SecantMatrix.Enclosure
