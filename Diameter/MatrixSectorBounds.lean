module

public import Diameter.MatrixPairBounds
import Diameter.BuildGroup0012

@[expose] public section

namespace Erdos1045.SecantMatrix.Enclosure

variable {m n : ℕ} {ι : Type*}

structure SectorBoxes (m : ℕ) where
  ρ : QI
  k : QI
  χ : QI
  α : QI
  W : Fin m → Fin m → QI
  σ : Fin m → QI

structure SectorBoxes.Holds (B : SectorBoxes m) (D : SectorData m) : Prop where
  rho : B.ρ.Holds D.ρ
  k : B.k.Holds D.k
  chi : B.χ.Holds D.χ
  alpha : B.α.Holds D.α
  W : ∀ i j, j < i → (B.W i j).Holds (D.W i j)
  sign : ∀ i, (B.σ i).Holds (D.σ i)

structure RowBoxes (m : ℕ) (ι : Type*) where
  R : Fin m → Row ι
  T : Fin m → Row ι
  Q : Fin m → Row ι
  P : Fin m → Row ι

structure RowBoxes.Holds (B : RowBoxes m ι) (U : Rows m ι) : Prop where
  R : ∀ i, CoversRow (B.R i) (U.R i)
  T : ∀ i, CoversRow (B.T i) (U.T i)
  Q : ∀ i, CoversRow (B.Q i) (U.Q i)
  P : ∀ i, CoversRow (B.P i) (U.P i)

def RowBoxes.shift (B : RowBoxes m ι) (p : Row (Fin m)) : RowBoxes m (Option ι) where
  R i := rowAffine (QI.point 0) (B.R i)
  T i := rowAffine (QI.point 0) (B.T i)
  Q i := rowAffine (QI.point 0) (B.Q i)
  P i := rowAffine (p i) (B.P i)

theorem RowBoxes.Holds.shift {B : RowBoxes m ι} {U : Rows m ι}
    {q : Row (Fin m)} {p : Fin m → ℝ} (h : B.Holds U) (hp : CoversRow q p) :
    (B.shift q).Holds (U.shift p) :=
  ⟨fun i => CoversRow.affine point_zero (h.R i), fun i => CoversRow.affine point_zero (h.T i),
    fun i => CoversRow.affine point_zero (h.Q i), fun i => CoversRow.affine (hp i) (h.P i)⟩

def energyTable (W : Fin m → Fin m → QI) (X : Fin m → Row ι) : Table ι :=
  tableSum Finset.univ fun i => tableSum (Finset.Iio i) fun j =>
    scale (W i j) (rowSquare (X i - X j))

def gaugeTable (u v : Row ι) (T : Fin m → Row ι) : Table ι :=
  rowSquare u + rowSquare v + scale (QI.point 4) (rowSquare (rowSum Finset.univ T))

def translationRow (n : ℕ) (b : Bool) : Row (Coord n) :=
  rowSum Finset.univ (fun i => unitRow i b)

theorem covers_translation (b : Bool) :
    CoversRow (translationRow n b) (translation n b) :=
  coversRow_sum fun i _ => covers_unitRow i b

theorem covers_gauge {U V : Row ι} {u v : ι → ℝ} {T : Fin m → Row ι}
    {t : Fin m → ι → ℝ} (hu : CoversRow U u) (hv : CoversRow V v)
    (ht : ∀ j, CoversRow (T j) (t j)) :
    Covers (gaugeTable U V T) (gaugeMatrix u v t) := by
  have h4 : (QI.point 4).Holds 4 := by norm_num [QI.Holds, QI.point]
  exact (hu.square.add hv.square).add
    (Covers.smul h4 (coversRow_sum (s := Finset.univ) (fun i _ => ht i)).square)

theorem covers_energy {W : Fin m → Fin m → QI} {w : Fin m → Fin m → ℝ}
    {X : Fin m → Row ι} {x : Fin m → ι → ℝ}
    (hw : ∀ i j, j < i → (W i j).Holds (w i j)) (hx : ∀ j, CoversRow (X j) (x j)) :
    Covers (energyTable W X) (energyMatrix w x) := by
  apply covers_sum
  intro i _
  apply covers_sum
  intro j hj
  exact Covers.smul (hw i j (Finset.mem_Iio.mp hj)) ((hx i).sub (hx j)).square

variable [NeZero m]

def omegaBox (n : ℕ) (X : Fin m → Row ι) (j : Fin m) : Row ι :=
  rowScale (QI.point ((n : ℚ) / 2)) (X (j + 1) - X j)

theorem covers_omegaBox (n : ℕ) {X : Fin m → Row ι} {x : Fin m → ι → ℝ}
    (hx : ∀ j, CoversRow (X j) (x j)) (j : Fin m) :
    CoversRow (omegaBox n X j) (omegaRow n x j) := by
  have hn : (QI.point ((n : ℚ) / 2)).Holds ((n : ℝ) / 2) := by
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using QI.holds_point ((n : ℚ) / 2)
  exact CoversRow.smul hn ((hx _).sub (hx _))

def correctionTable (n : ℕ) (B : SectorBoxes m) (V : RowBoxes m ι) : Table ι :=
  scale (QI.point (2 * (0.6 : ℚ) * n)) (tableSum Finset.univ fun j =>
    scale B.ρ.sq (rowSquare (V.T j)) - rowSquare (V.R j)) +
  (scale B.k.sq (energyTable B.W V.T) - energyTable B.W V.R) +
  scale (QI.point (2 * (0.4 : ℚ) / n)) (tableSum Finset.univ fun j =>
    scale (B.α.sq * (QI.point n).sq / QI.point 0.4) (rowSquare (V.T j)) +
    scale (B.χ.sq / QI.point 0.03) (rowSquare (omegaBox n V.R j)) +
    scale (B.χ.sq / QI.point 0.57) (rowSquare (V.P j)) -
    rowSquare (V.Q j - rowScale (B.σ j) (omegaBox n V.T j)))

theorem covers_correction (n : ℕ) {B : SectorBoxes m} {D : SectorData m}
    {V : RowBoxes m ι} {U : Rows m ι} (hb : B.Holds D) (hv : V.Holds U) :
    Covers (correctionTable n B V) (correctionMatrix n D U) := by
  have hn : (QI.point n).Holds (n : ℝ) := by simpa using QI.holds_point (n : ℚ)
  have ha : (QI.point (2 * (0.6 : ℚ) * n)).Holds (2 * (0.6 : ℝ) * n) := by
    norm_num [QI.Holds, QI.point]
  have hg : (QI.point (2 * (0.4 : ℚ) / n)).Holds (2 * (0.4 : ℝ) / n) := by
    norm_num [QI.Holds, QI.point]
  have h4 : (QI.point 0.4).Holds 0.4 := by norm_num [QI.Holds, QI.point]
  have h3 : (QI.point 0.03).Holds 0.03 := by norm_num [QI.Holds, QI.point]
  have h57 : (QI.point 0.57).Holds 0.57 := by norm_num [QI.Holds, QI.point]
  apply Covers.add
  · apply Covers.add
    · apply Covers.smul ha
      exact covers_sum fun j _ => (Covers.smul hb.rho.sq (hv.T j).square).sub (hv.R j).square
    · exact (Covers.smul hb.k.sq (covers_energy hb.W hv.T)).sub (covers_energy hb.W hv.R)
  · apply Covers.smul hg
    apply covers_sum
    intro j _
    apply Covers.sub
    · apply Covers.add
      · apply Covers.add
        · exact Covers.smul ((hb.alpha.sq.mul hn.sq).div h4 (by norm_num [QI.Away, QI.point]))
            (hv.T j).square
        · exact Covers.smul (hb.chi.sq.div h3 (by norm_num [QI.Away, QI.point]))
            (covers_omegaBox n hv.R j).square
      · exact Covers.smul (hb.chi.sq.div h57 (by norm_num [QI.Away, QI.point])) (hv.P j).square
    · exact ((hv.Q j).sub (CoversRow.smul (hb.sign j) (covers_omegaBox n hv.T j))).square

end Erdos1045.SecantMatrix.Enclosure
