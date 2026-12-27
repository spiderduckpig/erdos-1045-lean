module

public import Diameter.MatrixDigits
import Diameter.BuildAfterSmallSliceWin10

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed.Digits

open Enclosure

variable {m : ℕ} [NeZero m]

theorem negative {z : Fin (2*m) → ℂ} {L K : Fin (2*m) → Fin (2*m) → ℝ}
    {lam : Fin (2*m) → ℝ} {b : Fin m → Ball} {t : ℝ} {g : ℚ}
    {A : Input (2*m)} {B : PairData (2*m) (Fin (2*m))}
    {X : Reuse.Table m} {C : ℕ → ℕ → ℤ}
    (w : Fin (2*m) → Bool) (hC : VerifiedGrid (2*(2*m)+1) C)
    (hf : X.frame.Good m 40) (hr : X.Ready) (hX : X.Good)
    (hb : RowValid b (Secant.transverse Secant.mid (Secant.epsilon m) z))
    (hB : B.Holds z L K lam) (hs : A.Covers z L K) (hg : Real.log (Δ z) - t ≤ g)
    (h : scan (extended (poly A B w (QI.point g) + X.lookup w b)) C 0 (2*(2*m)+1) = true) :
    NegDef (Secant.losingMatrix w z L K lam t X.tau X.delta) := by
  have ht : Real.log (Δ z) - g ≤ t := by linarith only [hg]
  have hg' : (QI.point g).Holds (Real.log (Δ z) - (Real.log (Δ z) - g)) := by
    rw [sub_sub_cancel]
    exact QI.holds_point _
  apply exclusion_mono ht
  exact Reuse.negative w hC hf hr hX hb (valid_poly w hB hs hg') h

end Erdos1045.SecantMatrix.Fixed.Digits
