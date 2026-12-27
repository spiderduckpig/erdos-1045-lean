module

public import Diameter.MatrixFixedScan

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed

open Enclosure

variable {ι : Type*} [Fintype ι] {m n : ℕ} [NeZero m]

def promote (I : QI) : Ball := one * one * quantize I

theorem promote_holds {I : QI} {x : ℝ} (h : I.Holds x) :
    Holds (promote I) degreeThree x := by
  simpa only [promote, degreeThree, one_mul] using (one_holds.mul one_holds).mul (quantize_holds h)

def polyFixed (B : PairData n ι) (e : ι → Fin n × Fin n) (gap : QI) :
    FTable (Option (Coord n))
  | none, none => promote (gap - B.contact e)
  | some i, none => promote ((B.linear e i).scale (1/2))
  | none, some j => promote ((B.linear e j).scale (1/2))
  | some i, some j => homFixed B e i j

def rawExclusion (B : PairData n ι) (e : ι → Fin n × Fin n) (gap : QI)
    (S : SectorBoxes m) (V : RowBoxes m (Coord n)) (q : Row (Fin m)) :
    FTable (Option (Coord n)) :=
  polyFixed B e gap + correctionFixed n S (V.shift q) -
    gaugeFixed (rowAffine (QI.point 0) (translationRow n false))
      (rowAffine (QI.point 0) (translationRow n true)) (V.shift q).T

variable {B : PairData n ι} {D : SectorData m} {S : SectorBoxes m}
    {V : RowBoxes m (Coord n)} {U : Rows m (Coord n)} {z : Fin n → ℂ}
    {L K : Fin n → Fin n → ℝ} {lam : ι → ℝ} {q : Row (Fin m)}
    {p : Fin m → ℝ} {gap : QI} {t u : ℝ} {C : ℕ → ℕ → ℤ}

theorem valid_poly (e : ι → Fin n × Fin n) (hB : B.Holds z L K lam)
    (hg : gap.Holds (Real.log (Δ z) - t)) :
    Valid (polyFixed B e gap) (polyMatrix z L K e lam t) := by
  rintro (_ | i) (_ | j)
  · exact promote_holds (hg.sub (hB.contact e))
  · exact promote_holds (holds_half (hB.linear e j))
  · exact promote_holds (holds_half (hB.linear e i))
  · exact valid_hom hB e i j

theorem valid_exclusion (e : ι → Fin n × Fin n) (hB : B.Holds z L K lam)
    (hS : S.Holds D) (hV : V.Holds U) (hp : CoversRow q p)
    (hg : gap.Holds (Real.log (Δ z) - t)) :
    Valid (rawExclusion B e gap S V q) (exclusionMatrix z L K e lam t D U p) := by
  rw [Sym.exclusion_eq]
  exact ((valid_poly e hB hg).add (valid_correction n hS (hV.shift hp))).sub
    (valid_gauge (CoversRow.affine point_zero (covers_translation false))
      (CoversRow.affine point_zero (covers_translation true)) (hV.shift hp).T)

theorem border_mono {c d : ℝ} (hcd : c ≤ d) (v : ι → ℝ) (A : Mat ι)
    (x : Option ι → ℝ) : quad (border c v A) x ≤ quad (border d v A) x := by
  apply Finset.sum_le_sum
  rintro (_ | i) _
  · apply Finset.sum_le_sum
    rintro (_ | j) _
    · simp only [border, mul_assoc]
      exact mul_le_mul_of_nonneg_right hcd (mul_self_nonneg _)
    · exact le_rfl
  · apply Finset.sum_le_sum
    rintro (_ | j) _ <;> exact le_rfl

/-- Increasing the target subtracts a nonnegative square in the constant coordinate. -/
theorem exclusion_mono {e : ι → Fin n × Fin n} (htu : t ≤ u)
    (h : NegDef (exclusionMatrix z L K e lam t D U p)) :
    NegDef (exclusionMatrix z L K e lam u D U p) := by
  intro x hx
  refine lt_of_le_of_lt ?_ (h x hx)
  simp only [Sym.exclusion_eq, quad_minus, quad_plus, polyMatrix]
  exact sub_le_sub (add_le_add (border_mono
    (sub_le_sub (sub_le_sub le_rfl htu) le_rfl) _ _ _) le_rfl) le_rfl

/-- Only an upper bound on the logarithmic gap is needed. -/
theorem exclusion_negative {g : ℚ} (hC : VerifiedGrid (2*n+1) C)
    (e : ι → Fin n × Fin n) (hB : B.Holds z L K lam) (hS : S.Holds D)
    (hV : V.Holds U) (hp : CoversRow q p) (hg : Real.log (Δ z) - t ≤ g)
    (h : scan (extended (rawExclusion B e (QI.point g) S V q)) C 0 (2*n+1) = true) :
    NegDef (exclusionMatrix z L K e lam t D U p) := by
  have ht : Real.log (Δ z) - g ≤ t := by linarith only [hg]
  have hg' : (QI.point g).Holds (Real.log (Δ z) - (Real.log (Δ z) - g)) := by
    rw [sub_sub_cancel]
    exact QI.holds_point _
  apply exclusion_mono ht
  apply hC.negative (e := affineOrder n) (symmetrize_symm _)
  exact (valid_exclusion e hB hS hV hp hg').extended_onGrid h

end Erdos1045.SecantMatrix.Fixed
