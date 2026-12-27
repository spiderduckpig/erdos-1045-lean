module

public import Diameter.ProjectionLaplacian

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed.Direct

open Enclosure Sparse

variable {m : ℕ} [NeZero m] {ι : Type*} {s : Sites m ι}

def accelCorrection (s : Sites m ι) (w : Fin (2*m : ℕ) → Bool) (S : SectorBoxes m) (V : Data m ι) : FTable ι :=
  let a := QI.point (2 * (0.6 : ℚ) * (2*m : ℕ))
  let g := QI.point (2 * (0.4 : ℚ) / (2*m : ℕ))
  localSum s (fun j => weighted (a * S.ρ.sq) (V.T j) -
    weighted a (V.R j)) +
  (sparseEnergy s.idx S.k.sq S.W V.T - sparseEnergy s.idx (QI.point 1) S.W V.R) +
  localSum s (fun j =>
    weighted (g * (S.α.sq * (QI.point (2*m : ℕ)).sq / QI.point 0.4)) (V.T j) +
    weighted (g * (S.χ.sq / QI.point 0.03)) (omega V.R j) +
    weighted (g * (S.χ.sq / QI.point 0.57)) (V.P j) -
    weighted g (V.Q j - oriented w j (omega V.T j)))

theorem valid_accelCorrection (w : Fin (2*m : ℕ) → Bool) {S : SectorBoxes m} {D : SectorData m}
    {V : Data m ι} {U : Rows m ι} (hs : S.Holds D) (hv : Covers V U)
    (hsign : ∀ j, D.σ j = Secant.sign w j) (hr : Supported s U) :
    Valid (accelCorrection s w S V) (correctionMatrix (2*m : ℕ) D U) := by
  have hn : (QI.point (2*m : ℕ)).Holds ((2*m : ℕ) : ℝ) := by simpa using QI.holds_point ((2*m : ℕ) : ℚ)
  have ha : (QI.point (2 * (0.6 : ℚ) * (2*m : ℕ))).Holds (2 * (0.6 : ℝ) * (2*m : ℕ)) := by
    norm_num [QI.Holds, QI.point]
  have hg : (QI.point (2 * (0.4 : ℚ) / (2*m : ℕ))).Holds (2 * (0.4 : ℝ) / (2*m : ℕ)) := by
    norm_num [QI.Holds, QI.point]
  have h4 : (QI.point 0.4).Holds 0.4 := by norm_num [QI.Holds, QI.point]
  have h3 : (QI.point 0.03).Holds 0.03 := by norm_num [QI.Holds, QI.point]
  have h57 : (QI.point 0.57).Holds 0.57 := by norm_num [QI.Holds, QI.point]
  simp only [correctionMatrix, Finset.smul_sum, smul_add, smul_sub, smul_smul]
  apply Valid.add
  · apply Valid.add
    · apply valid_localSum
      · intro j
        exact (valid_weighted (ha.mul hs.rho.sq) (hv.T j)).sub
          (valid_weighted ha (hv.R j))
      · intro j p q hj
        simp [square, outer, hr.T j p (outside hj).1, hr.R j p (outside hj).1]
      · intro j p q hj
        simp [square, outer, hr.T j q (outside hj).1, hr.R j q (outside hj).1]
    · have hR := valid_sparseEnergy point_one hs.W hv.R hr.R
      rw [one_smul] at hR
      exact (valid_sparseEnergy hs.k.sq hs.W hv.T hr.T).sub hR
  · apply valid_localSum
    · intro j
      apply Valid.sub
      · apply Valid.add
        · apply Valid.add
          · exact valid_weighted
              (hg.mul ((hs.alpha.sq.mul hn.sq).div h4 (by norm_num [QI.Away, QI.point])))
              (hv.T j)
          · exact valid_weighted (hg.mul (hs.chi.sq.div h3 (by norm_num [QI.Away, QI.point])))
              (valid_omega hv.R j)
        · exact valid_weighted (hg.mul (hs.chi.sq.div h57 (by norm_num [QI.Away, QI.point])))
            (hv.P j)
      · exact valid_weighted hg ((hv.Q j).sub (valid_oriented w j (valid_omega hv.T j) (hsign j)))
    · intro j p q hj
      obtain ⟨a, b⟩ := outside hj
      simp [square, outer, omegaRow, hr.T j p a, hr.T _ p b, hr.R j p a, hr.R _ p b,
        hr.Q j p hj, hr.P j p hj]
    · intro j p q hj
      obtain ⟨a, b⟩ := outside hj
      simp [square, outer, omegaRow, hr.T j q a, hr.T _ q b, hr.R j q a, hr.R _ q b,
        hr.Q j q hj, hr.P j q hj]


def accel (S : SectorBoxes m) (V : Data m (Coord (2*m))) (w : Fin (2*m) → Bool) :=
  accelCorrection (Sparse.flat m) w S V -
    gauge (Sparse.flat m).idx (trans (2*m) false) (trans (2*m) true) V.T

theorem valid_accel (w : Fin (2*m) → Bool) {S : SectorBoxes m} {D : SectorData m}
    {V : Data m (Coord (2*m))} {U : Rows m (Coord (2*m))} (hs : S.Holds D) (hv : Covers V U)
    (hsign : ∀ j, D.σ j = Secant.sign w j) (hr : Supported (Sparse.flat m) U) :
    Valid (accel S V w) (correctionMatrix (2*m : ℕ) D U -
      gaugeMatrix (translation (2*m) false) (translation (2*m) true) U.T) :=
  (valid_accelCorrection w hs hv hsign hr).sub
    (valid_gauge (valid_trans false) (valid_trans true) hv.T hr.T)

end Erdos1045.SecantMatrix.Fixed.Direct
