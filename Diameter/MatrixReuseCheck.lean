module

public import Diameter.MatrixReuseTable

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed.Reuse

open Enclosure

variable {m n : ℕ} [NeZero m] {X : Table m} {C : ℕ → ℕ → ℤ}

theorem onGrid {A : Mat (Option (Coord n))} {M : FTable (Option (Coord n))}
    (hv : ∀ i j, affineOrder n j ≤ affineOrder n i → Holds (M i j) degreeThree (A i j))
    (h : scan (extended M) C 0 (2*n+1) = true) : OnGrid (affineOrder n) C A := by
  intro i j hji
  have hf := Fixed.scan_iff.mp h (affineOrder n i).val (Nat.zero_le _) (by rw [zero_add]; exact (affineOrder n i).isLt)
    (affineOrder n j).val hji
  rw [extended, coordinate_affineOrder, coordinate_affineOrder] at hf
  exact hf.bound (by decide) (degreeThree_eq ▸ hv i j hji)

def Table.Ready (Y : Table m) : Prop :=
  (Regular.parameters m 40 Y.tau Y.delta 0 0).Safe m 40

instance (Y : Table m) : Decidable Y.Ready := by unfold Table.Ready; infer_instance

theorem sector_holds (hf : X.frame.Good m 40) (hr : X.Ready) (w : Fin (2*m) → Bool) :
    (X.sector w).Holds
      (Secant.data w X.tau X.delta 0 (Secant.epsilon m) (Secant.cosine m) 0) := by
  have h := Regular.coefficients_hold w 40 X.tau X.delta 0 0 hr
  rw [Rat.cast_zero] at h
  exact hf.sector h

theorem negative {z : Fin (2*m) → ℂ} {L K : Fin (2*m) → Fin (2*m) → ℝ}
    {lam : Fin (2*m) → ℝ} {b : Fin m → Ball} {t : ℝ}
    {F : FTable (Option (Coord (2*m)))}
    (w : Fin (2*m) → Bool) (hC : VerifiedGrid (2*(2*m)+1) C)
    (hf : X.frame.Good m 40) (hr : X.Ready) (hX : X.Good)
    (hb : RowValid b (Secant.transverse Secant.mid (Secant.epsilon m) z))
    (hpoly : Valid F (polyMatrix z L K (Word.endpoints w) lam t))
    (h : scan (extended (F + X.lookup w b)) C 0 (2*(2*m)+1) = true) :
    NegDef (Secant.losingMatrix w z L K lam t X.tau X.delta) := by
  apply hC.negative (e := affineOrder (2*m)) (A := Secant.losingMatrix w z L K lam t X.tau X.delta) (symmetrize_symm _)
  rw [Secant.losingMatrix, Sym.exclusion_eq, add_sub_assoc]
  apply onGrid _ h
  intro i j hji
  have hV := (Direct.frame_holds hf).shift hb
  have hU := (Sparse.supported Secant.grid Secant.mid (Secant.epsilon m)).shift
    (Secant.transverse Secant.mid (Secant.epsilon m) z)
  have hextra := (Direct.valid_correction w (sector_holds hf hr w) hV (fun _ => rfl) hU).sub
    (Direct.valid_gauge (Direct.valid_aff (zero _) (Direct.valid_trans false))
      (Direct.valid_aff (zero _) (Direct.valid_trans true)) hV.T hU.T)
  exact (hpoly i j).add ((hX.within w b i j hji).holds (hextra i j))

theorem fast_negative {B : PairData (2*m) (Fin (2*m))} {z : Fin (2*m) → ℂ}
    {L K : Fin (2*m) → Fin (2*m) → ℝ} {lam : Fin (2*m) → ℝ}
    {b : Fin m → Ball} {t : ℝ} {g : ℚ}
    (w : Fin (2*m) → Bool) (hC : VerifiedGrid (2*(2*m)+1) C)
    (hf : X.frame.Good m 40) (hr : X.Ready) (hX : X.Good)
    (hb : RowValid b (Secant.transverse Secant.mid (Secant.epsilon m) z))
    (hB : B.Holds z L K lam) (hs : Fast.Safe B) (hg : Real.log (Δ z) - t ≤ g)
    (h : scan (extended (Fast.poly B w (QI.point g) + X.lookup w b)) C 0 (2*(2*m)+1) = true) :
    NegDef (Secant.losingMatrix w z L K lam t X.tau X.delta) := by
  have ht : Real.log (Δ z) - g ≤ t := by linarith only [hg]
  have hg' : (QI.point g).Holds (Real.log (Δ z) - (Real.log (Δ z) - g)) := by
    rw [sub_sub_cancel]
    exact QI.holds_point _
  apply exclusion_mono ht
  exact negative w hC hf hr hX hb (Fast.valid_poly w hB hs hg') h

end Erdos1045.SecantMatrix.Fixed.Reuse
