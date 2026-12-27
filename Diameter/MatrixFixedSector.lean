module

public import Diameter.MatrixFixedPair

@[expose] public section

namespace Erdos1045.SecantMatrix.Fixed

open Enclosure

variable {m n : ℕ} {ι : Type*}

def RowValid (u : ι → Ball) (v : ι → ℝ) : Prop := ∀ i, Holds (u i) scale (v i)

def roundRow (u : Row ι) : ι → Ball := fun i => quantize (u i)

theorem valid_round {u : Row ι} {v : ι → ℝ} (h : CoversRow u v) : RowValid (roundRow u) v :=
  fun i => quantize_holds (h i)

theorem RowValid.sub {u v : ι → Ball} {a b : ι → ℝ} (hu : RowValid u a) (hv : RowValid v b) :
    RowValid (u - v) (a - b) := fun i => (hu i).sub (hv i)

def weighted (c : QI) (v : ι → Ball) : FTable ι :=
  fun i j => v i * v j * quantize c

theorem valid_weighted {c : QI} {r : ℝ} {u : ι → Ball} {v : ι → ℝ}
    (hc : c.Holds r) (hv : RowValid u v) : Valid (weighted c u) (r • square v) := by
  intro i j
  change Holds _ _ (r * (v i * v j))
  rw [mul_comm r]
  exact ((hv i).mul (hv j)).mul (quantize_holds hc)

def energyFixed (c : QI) (W : Fin m → Fin m → QI) (X : Fin m → Row ι) : FTable ι :=
  tableSum Finset.univ fun i => tableSum (Finset.Iio i) fun j =>
    weighted (c * W i j) (roundRow (X i) - roundRow (X j))

theorem valid_energy {c : QI} {r : ℝ} {W : Fin m → Fin m → QI} {w : Fin m → Fin m → ℝ}
    {X : Fin m → Row ι} {x : Fin m → ι → ℝ} (hc : c.Holds r)
    (hw : ∀ i j, j < i → (W i j).Holds (w i j)) (hx : ∀ j, CoversRow (X j) (x j)) :
    Valid (energyFixed c W X) (r • energyMatrix w x) := by
  simp only [energyMatrix, Finset.smul_sum, smul_smul]
  apply valid_sum
  intro i _
  apply valid_sum
  intro j hj
  exact valid_weighted (hc.mul (hw i j (Finset.mem_Iio.mp hj)))
    ((valid_round (hx i)).sub (valid_round (hx j)))

def gaugeFixed (u v : Row ι) (T : Fin m → Row ι) : FTable ι :=
  weighted (QI.point 1) (roundRow u) + weighted (QI.point 1) (roundRow v) +
    weighted (QI.point 4) (fun i => sum Finset.univ fun j => roundRow (T j) i)

theorem valid_gauge {U V : Row ι} {u v : ι → ℝ} {T : Fin m → Row ι}
    {t : Fin m → ι → ℝ} (hu : CoversRow U u) (hv : CoversRow V v)
    (ht : ∀ j, CoversRow (T j) (t j)) :
    Valid (gaugeFixed U V T) (gaugeMatrix u v t) := by
  have h4 : (QI.point 4).Holds 4 := by norm_num [QI.Holds, QI.point]
  have hv' : RowValid (fun i => sum Finset.univ fun j => roundRow (T j) i) (∑ j, t j) := by
    intro i
    rw [Finset.sum_apply]
    exact holds_sum fun j _ => valid_round (ht j) i
  simpa only [gaugeFixed, gaugeMatrix, one_smul] using
    ((valid_weighted point_one (valid_round hu)).add (valid_weighted point_one (valid_round hv))).add
      (valid_weighted h4 hv')

variable [NeZero m]

def correctionFixed (n : ℕ) (S : SectorBoxes m) (V : RowBoxes m ι) : FTable ι :=
  let a := QI.point (2 * (0.6 : ℚ) * n)
  let g := QI.point (2 * (0.4 : ℚ) / n)
  tableSum Finset.univ (fun j => weighted (a * S.ρ.sq) (roundRow (V.T j)) -
    weighted a (roundRow (V.R j))) +
  (energyFixed S.k.sq S.W V.T - energyFixed (QI.point 1) S.W V.R) +
  tableSum Finset.univ (fun j =>
    weighted (g * (S.α.sq * (QI.point n).sq / QI.point 0.4)) (roundRow (V.T j)) +
    weighted (g * (S.χ.sq / QI.point 0.03)) (roundRow (omegaBox n V.R j)) +
    weighted (g * (S.χ.sq / QI.point 0.57)) (roundRow (V.P j)) -
    weighted g (roundRow (V.Q j - rowScale (S.σ j) (omegaBox n V.T j))))

theorem valid_correction (n : ℕ) {S : SectorBoxes m} {D : SectorData m}
    {V : RowBoxes m ι} {U : Rows m ι} (hs : S.Holds D) (hv : V.Holds U) :
    Valid (correctionFixed n S V) (correctionMatrix n D U) := by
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
    · apply valid_sum
      intro j _
      exact (valid_weighted (ha.mul hs.rho.sq) (valid_round (hv.T j))).sub
        (valid_weighted ha (valid_round (hv.R j)))
    · have hR := valid_energy point_one hs.W hv.R
      rw [one_smul] at hR
      exact (valid_energy hs.k.sq hs.W hv.T).sub hR
  · apply valid_sum
    intro j _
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

variable [Fintype ι]

def rawStationary (B : PairData n ι) (e : ι → Fin n × Fin n) (S : SectorBoxes m)
    (V : RowBoxes m (Coord n)) : FTable (Coord n) :=
  homFixed B e + correctionFixed n S V -
    gaugeFixed (translationRow n false) (translationRow n true) V.T

theorem valid_stationary {B : PairData n ι} {D : SectorData m} {S : SectorBoxes m}
    {V : RowBoxes m (Coord n)} {U : Rows m (Coord n)} {z : Fin n → ℂ}
    {L K : Fin n → Fin n → ℝ} {lam : ι → ℝ} (e : ι → Fin n × Fin n)
    (hB : B.Holds z L K lam) (hS : S.Holds D) (hV : V.Holds U) :
    Valid (rawStationary B e S V) (homMatrix z L K e lam + correctionMatrix n D U -
      gaugeMatrix (translation n false) (translation n true) U.T) :=
  (((valid_hom hB e).add (valid_correction n hS hV)).sub
    (valid_gauge (covers_translation false) (covers_translation true) hV.T))

end Erdos1045.SecantMatrix.Fixed
