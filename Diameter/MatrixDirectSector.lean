module

public import Diameter.MatrixDirectRows

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed.Direct

open Enclosure Sparse

variable {ι : Type*} {n m : ℕ} {idx : ι → Fin m}

def energy (idx : ι → Fin m) (c : QI) (W : Fin m → Fin m → QI)
    (X : Fin m → ι → Ball) : FTable ι :=
  pairSum idx fun i j => weighted (c * W i j) (X i - X j)

theorem valid_energy {c : QI} {r : ℝ} {W : Fin m → Fin m → QI} {w : Fin m → Fin m → ℝ}
    {X : Fin m → ι → Ball} {x : Fin m → ι → ℝ} (hc : c.Holds r)
    (hw : ∀ i j, j < i → (W i j).Holds (w i j)) (hx : ∀ j, RowValid (X j) (x j))
    (hr : Routed idx x) : Valid (energy idx c W X) (r • energyMatrix w x) := by
  simp only [energyMatrix, Finset.smul_sum, smul_smul]
  apply valid_pairSum
  · intro i j hji
    exact valid_weighted (hc.mul (hw i j hji)) ((hx i).sub (hx j))
  · intro i j _ p q hne
    constructor
    · by_contra! hn
      exact hne (by simp [square, outer, hr i p hn.1, hr j p hn.2])
    · by_contra! hn
      exact hne (by simp [square, outer, hr i q hn.1, hr j q hn.2])

def gauge (idx : ι → Fin m) (u v : ι → Ball) (T : Fin m → ι → Ball) : FTable ι :=
  weighted (QI.point 1) u + weighted (QI.point 1) v +
    weighted (QI.point 4) (fun i => T (idx i) i)

theorem valid_gauge {U V : ι → Ball} {u v : ι → ℝ} {T : Fin m → ι → Ball}
    {t : Fin m → ι → ℝ} (hu : RowValid U u) (hv : RowValid V v)
    (ht : ∀ j, RowValid (T j) (t j)) (hr : Routed idx t) :
    Valid (gauge idx U V T) (gaugeMatrix u v t) := by
  have h4 : (QI.point 4).Holds 4 := by norm_num [QI.Holds, QI.point]
  have hT : RowValid (fun i => T (idx i) i) (∑ j, t j) := by
    intro i
    rw [Finset.sum_apply, Finset.sum_eq_single (idx i)]
    · exact ht _ i
    · exact fun j _ hj => hr _ _ (Ne.symm hj)
    · exact fun h => (h (Finset.mem_univ _)).elim
  simpa only [gauge, gaugeMatrix, one_smul] using
    ((valid_weighted point_one hu).add (valid_weighted point_one hv)).add
      (valid_weighted h4 hT)

def trans (n : ℕ) (b : Bool) : Coord n → Ball :=
  fun p => if p.2 = b then one else 0

theorem valid_trans (b : Bool) : RowValid (trans n b) (translation n b) := by
  rintro ⟨i,c⟩
  by_cases h : c = b
  · simp [translation, axis, trans, h, one_holds]
  · simp [translation, axis, trans, h, zero]

variable [NeZero m] {s : Sites m ι}

def omega (X : Fin m → ι → Ball) (j : Fin m) (p : ι) : Ball :=
  let d := X (j + 1) p - X j p
  ⟨(m : ℤ) * d.c, (m : ℤ) * d.r⟩

theorem valid_omega {X : Fin m → ι → Ball} {x : Fin m → ι → ℝ}
    (h : ∀ i, RowValid (X i) (x i)) (j : Fin m) :
    RowValid (omega X j) (omegaRow (↑(2*m : ℕ)) x j) := by
  intro p
  rw [omegaRow, Pi.smul_apply, smul_eq_mul, show (↑(2*m : ℕ) : ℝ) / 2 = m by push_cast; ring]
  exact ((h (j+1) p).sub (h j p)).nat_mul m

def oriented (w : Fin (2*m : ℕ) → Bool) (j : Fin m) (u : ι → Ball) : ι → Ball :=
  if w (Secant.slot j) then u else -u

omit [NeZero m] in
theorem valid_oriented (w : Fin (2*m : ℕ) → Bool) (j : Fin m) {u : ι → Ball} {x : ι → ℝ}
    {r : ℝ} (h : RowValid u x) (hr : r = Secant.sign w j) : RowValid (oriented w j u) (r • x) := by
  rw [hr, Secant.sign, oriented]
  split
  · rw [one_smul]
    exact h
  · rw [neg_smul, one_smul]
    exact fun i => (h i).neg

def correction (s : Sites m ι) (w : Fin (2*m : ℕ) → Bool) (S : SectorBoxes m) (V : Data m ι) : FTable ι :=
  let a := QI.point (2 * (0.6 : ℚ) * (2*m : ℕ))
  let g := QI.point (2 * (0.4 : ℚ) / (2*m : ℕ))
  localSum s (fun j => weighted (a * S.ρ.sq) (V.T j) -
    weighted a (V.R j)) +
  (energy s.idx S.k.sq S.W V.T - energy s.idx (QI.point 1) S.W V.R) +
  localSum s (fun j =>
    weighted (g * (S.α.sq * (QI.point (2*m : ℕ)).sq / QI.point 0.4)) (V.T j) +
    weighted (g * (S.χ.sq / QI.point 0.03)) (omega V.R j) +
    weighted (g * (S.χ.sq / QI.point 0.57)) (V.P j) -
    weighted g (V.Q j - oriented w j (omega V.T j)))

theorem valid_correction (w : Fin (2*m : ℕ) → Bool) {S : SectorBoxes m} {D : SectorData m}
    {V : Data m ι} {U : Rows m ι} (hs : S.Holds D) (hv : Covers V U)
    (hsign : ∀ j, D.σ j = Secant.sign w j) (hr : Supported s U) :
    Valid (correction s w S V) (correctionMatrix (2*m : ℕ) D U) := by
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
    · have hR := valid_energy point_one hs.W hv.R hr.R
      rw [one_smul] at hR
      exact (valid_energy hs.k.sq hs.W hv.T hr.T).sub hR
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

end Erdos1045.SecantMatrix.Fixed.Direct
