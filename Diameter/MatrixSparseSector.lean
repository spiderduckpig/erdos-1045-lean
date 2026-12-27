module

public import Diameter.MatrixSparseSites

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed.Sparse

open Enclosure

variable {ι : Type*} {n m : ℕ} {idx : ι → Fin m}

def energy (idx : ι → Fin m) (c : QI) (W : Fin m → Fin m → QI)
    (X : Fin m → Row ι) : FTable ι :=
  pairSum idx fun i j => weighted (c * W i j) (roundRow (X i) - roundRow (X j))

theorem valid_energy {c : QI} {r : ℝ} {W : Fin m → Fin m → QI} {w : Fin m → Fin m → ℝ}
    {X : Fin m → Row ι} {x : Fin m → ι → ℝ} (hc : c.Holds r)
    (hw : ∀ i j, j < i → (W i j).Holds (w i j)) (hx : ∀ j, CoversRow (X j) (x j))
    (hr : Routed idx x) : Valid (energy idx c W X) (r • energyMatrix w x) := by
  simp only [energyMatrix, Finset.smul_sum, smul_smul]
  apply valid_pairSum
  · intro i j hji
    exact valid_weighted (hc.mul (hw i j hji)) ((valid_round (hx i)).sub (valid_round (hx j)))
  · intro i j _ p q hne
    constructor
    · by_contra! hn
      exact hne (by simp [square, outer, hr i p hn.1, hr j p hn.2])
    · by_contra! hn
      exact hne (by simp [square, outer, hr i q hn.1, hr j q hn.2])

def axisBox (n : ℕ) (b : Bool) : Row (Coord n) :=
  fun p => if p.2 = b then QI.point 1 else QI.point 0

theorem axisBox_holds (b : Bool) : CoversRow (axisBox n b) (translation n b) := by
  rintro ⟨i,c⟩
  by_cases h : c = b
  · simp [translation, axis, axisBox, h, point_one]
  · simp [translation, axis, axisBox, h, point_zero]

def gauge (idx : ι → Fin m) (u v : Row ι) (T : Fin m → Row ι) : FTable ι :=
  weighted (QI.point 1) (roundRow u) + weighted (QI.point 1) (roundRow v) +
    weighted (QI.point 4) (fun i => roundRow (T (idx i)) i)

theorem valid_gauge {U V : Row ι} {u v : ι → ℝ} {T : Fin m → Row ι}
    {t : Fin m → ι → ℝ} (hu : CoversRow U u) (hv : CoversRow V v)
    (ht : ∀ j, CoversRow (T j) (t j)) (hr : Routed idx t) :
    Valid (gauge idx U V T) (gaugeMatrix u v t) := by
  have h4 : (QI.point 4).Holds 4 := by norm_num [QI.Holds, QI.point]
  have hT : RowValid (fun i => roundRow (T (idx i)) i) (∑ j, t j) := by
    intro i
    rw [Finset.sum_apply, Finset.sum_eq_single (idx i)]
    · exact valid_round (ht _) i
    · exact fun j _ hj => hr _ _ (Ne.symm hj)
    · exact fun h => (h (Finset.mem_univ _)).elim
  simpa only [gauge, gaugeMatrix, one_smul] using
    ((valid_weighted point_one (valid_round hu)).add (valid_weighted point_one (valid_round hv))).add
      (valid_weighted h4 hT)

variable [NeZero m] {s : Sites m ι}

/-- Terms involving center increments are supported on two consecutive
half-period positions. The constant coordinate can see every increment. -/
def localSum (s : Sites m ι) (F : Fin m → FTable ι) : FTable ι :=
  fun p q => sum (s.adj p ∩ s.adj q) fun i => F i p q

theorem valid_localSum {F : Fin m → FTable ι} {A : Fin m → Mat ι}
    (h : ∀ i, Valid (F i) (A i))
    (hl : ∀ i p q, i ∉ s.adj p → A i p q = 0)
    (hr : ∀ i p q, i ∉ s.adj q → A i p q = 0) :
    Valid (localSum s F) (∑ i, A i) := by
  intro p q
  simp only [Finset.sum_apply]
  refine holds_subset (fun i => h i p q) ?_
  intro i hi
  exact Finset.mem_inter.mpr ⟨Classical.byContradiction fun hn => hi (hl i p q hn),
    Classical.byContradiction fun hn => hi (hr i p q hn)⟩

def correction (s : Sites m ι) (n : ℕ) (S : SectorBoxes m) (V : RowBoxes m ι) : FTable ι :=
  let a := QI.point (2 * (0.6 : ℚ) * n)
  let g := QI.point (2 * (0.4 : ℚ) / n)
  localSum s (fun j => weighted (a * S.ρ.sq) (roundRow (V.T j)) -
    weighted a (roundRow (V.R j))) +
  (energy s.idx S.k.sq S.W V.T - energy s.idx (QI.point 1) S.W V.R) +
  localSum s (fun j =>
    weighted (g * (S.α.sq * (QI.point n).sq / QI.point 0.4)) (roundRow (V.T j)) +
    weighted (g * (S.χ.sq / QI.point 0.03)) (roundRow (omegaBox n V.R j)) +
    weighted (g * (S.χ.sq / QI.point 0.57)) (roundRow (V.P j)) -
    weighted g (roundRow (V.Q j - rowScale (S.σ j) (omegaBox n V.T j))))

theorem valid_correction (n : ℕ) {S : SectorBoxes m} {D : SectorData m}
    {V : RowBoxes m ι} {U : Rows m ι} (hs : S.Holds D) (hv : V.Holds U) (hr : Supported s U) :
    Valid (correction s n S V) (correctionMatrix n D U) := by
  have hn : (QI.point n).Holds (n : ℝ) := by simpa using QI.holds_point (n : ℚ)
  have ha : (QI.point (2 * (0.6 : ℚ) * n)).Holds (2 * (0.6 : ℝ) * n) := by
    norm_num [QI.Holds, QI.point]
  have hg : (QI.point (2 * (0.4 : ℚ) / n)).Holds (2 * (0.4 : ℝ) / n) := by
    norm_num [QI.Holds, QI.point]
  have h4 : (QI.point 0.4).Holds 0.4 := by norm_num [QI.Holds, QI.point]
  have h3 : (QI.point 0.03).Holds 0.03 := by norm_num [QI.Holds, QI.point]
  have h57 : (QI.point 0.57).Holds 0.57 := by norm_num [QI.Holds, QI.point]
  simp only [correctionMatrix, Finset.smul_sum, smul_add, smul_sub, smul_smul]
  apply Valid.add
  · apply Valid.add
    · apply valid_localSum
      · intro j
        exact (valid_weighted (ha.mul hs.rho.sq) (valid_round (hv.T j))).sub
          (valid_weighted ha (valid_round (hv.R j)))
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
              (valid_round (hv.T j))
          · exact valid_weighted (hg.mul (hs.chi.sq.div h3 (by norm_num [QI.Away, QI.point])))
              (valid_round (covers_omegaBox n hv.R j))
        · exact valid_weighted (hg.mul (hs.chi.sq.div h57 (by norm_num [QI.Away, QI.point])))
            (valid_round (hv.P j))
      · exact valid_weighted hg (valid_round
          ((hv.Q j).sub (CoversRow.smul (hs.sign j) (covers_omegaBox n hv.T j))))
    · intro j p q hj
      obtain ⟨a, b⟩ := outside hj
      simp [square, outer, omegaRow, hr.T j p a, hr.T _ p b, hr.R j p a, hr.R _ p b,
        hr.Q j p hj, hr.P j p hj]
    · intro j p q hj
      obtain ⟨a, b⟩ := outside hj
      simp [square, outer, omegaRow, hr.T j q a, hr.T _ q b, hr.R j q a, hr.R _ q b,
        hr.Q j q hj, hr.P j q hj]

end Erdos1045.SecantMatrix.Fixed.Sparse
