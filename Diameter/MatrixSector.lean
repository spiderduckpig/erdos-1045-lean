module

public import Diameter.MatrixAssembly
public import Diameter.MatrixIndex
public import Diameter.SecantSector
import Diameter.BuildGroup0007

@[expose] public section

noncomputable section

namespace Erdos1045.SecantMatrix

/-- The scalar coefficients and half-period weights used in all three sector estimates. -/
structure SectorData (m : ℕ) where
  ρ : ℝ
  k : ℝ
  χ : ℝ
  α : ℝ
  W : Fin m → Fin m → ℝ
  σ : Fin m → ℝ

/-- Four real linear measurements at each slot. -/
structure Rows (m : ℕ) (ι : Type*) where
  R : Fin m → ι → ℝ
  T : Fin m → ι → ℝ
  Q : Fin m → ι → ℝ
  P : Fin m → ι → ℝ

variable {ι : Type*} {m n : ℕ}

/-- Extend the displacement measurements by a constant only in the last component. -/
def Rows.shift (U : Rows m ι) (p : Fin m → ℝ) : Rows m (Option ι) where
  R i := affine 0 (U.R i)
  T i := affine 0 (U.T i)
  Q i := affine 0 (U.Q i)
  P i := affine (p i) (U.P i)

def energyMatrix (W : Fin m → Fin m → ℝ) (X : Fin m → ι → ℝ) : Mat ι :=
  ∑ i, ∑ j ∈ Finset.Iio i, W i j • square (X i - X j)

def gaugeMatrix (u v : ι → ℝ) (T : Fin m → ι → ℝ) : Mat ι :=
  square u + square v + (4 : ℝ) • square (∑ j, T j)

def translation (n : ℕ) (b : Bool) : Coord n → ℝ := ∑ i, axis i b

variable [Fintype ι]

theorem quad_energyMatrix (W : Fin m → Fin m → ℝ) (X : Fin m → ι → ℝ) (y : ι → ℝ) :
    quad (energyMatrix W X) y = Secant.energy W (fun j => lin (X j) y) := by
  simp only [energyMatrix, quad_finset_sum, quad_smul, quad_square, lin_sub, Secant.energy]

theorem quad_gaugeMatrix (u v : ι → ℝ) (T : Fin m → ι → ℝ) (x : Fin n → ℂ)
    (y : ι → ℝ) (hu : lin u y = (∑ i, x i).re) (hv : lin v y = (∑ i, x i).im) :
    quad (gaugeMatrix u v T) y = Secant.gauge x (fun j => lin (T j) y) := by
  simp only [gaugeMatrix, quad_plus, quad_smul, quad_square, lin_sum, hu, hv,
    Secant.gauge, Complex.sq_norm, Complex.normSq_apply]
  simp only [sq]

theorem lin_translation_re (x : Fin n → ℂ) :
    lin (translation n false) (coords x) = (∑ i, x i).re := by
  simp only [translation, lin_sum, lin_axis, coords_real, Complex.re_sum]

theorem lin_translation_im (x : Fin n → ℂ) :
    lin (translation n true) (coords x) = (∑ i, x i).im := by
  simp only [translation, lin_sum, lin_axis, coords_imag, Complex.im_sum]

variable [NeZero m]

def omegaRow (N : ℝ) (X : Fin m → ι → ℝ) (j : Fin m) : ι → ℝ :=
  (N / 2) • (X (j + 1) - X j)

theorem lin_omegaRow (N : ℝ) (X : Fin m → ι → ℝ) (y : ι → ℝ) (j : Fin m) :
    lin (omegaRow N X j) y = Secant.omega N (fun i => lin (X i) y) j := by
  rw [omegaRow, lin_smul, lin_sub]
  rfl

/-- A sum of signed rank-one updates representing the sector slacks. -/
def correctionMatrix (N : ℝ) (D : SectorData m) (U : Rows m ι) : Mat ι :=
  (2 * (0.6 : ℝ) * N) • (∑ j, (D.ρ ^ 2 • square (U.T j) - square (U.R j))) +
  (D.k ^ 2 • energyMatrix D.W U.T - energyMatrix D.W U.R) +
  (2 * (0.4 : ℝ) / N) • (∑ j,
    ((D.α ^ 2 * N ^ 2 / 0.4) • square (U.T j) +
     (D.χ ^ 2 / 0.03) • square (omegaRow N U.R j) +
     (D.χ ^ 2 / 0.57) • square (U.P j) -
     square (U.Q j - D.σ j • omegaRow N U.T j)))

theorem quad_correctionMatrix (N : ℝ) (D : SectorData m) (U : Rows m ι) (y : ι → ℝ) :
    quad (correctionMatrix N D U) y =
      Secant.correction N D.ρ D.k D.χ D.α D.W D.σ
        (fun j => lin (U.R j) y) (fun j => lin (U.T j) y)
        (fun j => lin (U.Q j) y) (fun j => lin (U.P j) y) := by
  simp only [correctionMatrix, quad_plus, quad_minus, quad_smul, quad_finset_sum,
    quad_square, quad_energyMatrix, lin_sub, lin_smul, lin_omegaRow, Secant.correction]

/-- The sector correction evaluated on a displacement, with the shift in the
tangential center increment prescribed separately. -/
def slack (D : SectorData m) (U : Rows m (Coord n)) (p : Fin m → ℝ) (x : Fin n → ℂ) : ℝ :=
  Secant.correction n D.ρ D.k D.χ D.α D.W D.σ
    (fun j => lin (U.R j) (coords x)) (fun j => lin (U.T j) (coords x))
    (fun j => lin (U.Q j) (coords x)) (fun j => p j + lin (U.P j) (coords x))

def penalty (U : Rows m (Coord n)) (x : Fin n → ℂ) : ℝ :=
  Secant.gauge x (fun j => lin (U.T j) (coords x))

/-- The full matrix for the stationary comparison. -/
def stationaryMatrix (z₀ : Fin n → ℂ) (L K : Fin n → Fin n → ℝ)
    (e : ι → Fin n × Fin n) (lam : ι → ℝ) (D : SectorData m) (U : Rows m (Coord n)) :
    Mat (Coord n) :=
  symmetrize (homMatrix z₀ L K e lam + correctionMatrix n D U -
    gaugeMatrix (translation n false) (translation n true) U.T)

/-- The full matrix with a homogenizing coordinate for a losing graph. -/
def exclusionMatrix (z₀ : Fin n → ℂ) (L K : Fin n → Fin n → ℝ)
    (e : ι → Fin n × Fin n) (lam : ι → ℝ) (t : ℝ) (D : SectorData m)
    (U : Rows m (Coord n)) (p : Fin m → ℝ) : Mat (Option (Coord n)) :=
  symmetrize (polyMatrix z₀ L K e lam t + correctionMatrix n D (U.shift p) -
    gaugeMatrix (affine 0 (translation n false)) (affine 0 (translation n true)) (U.shift p).T)

variable (z₀ x : Fin n → ℂ) (L K : Fin n → Fin n → ℝ)
  (e : ι → Fin n × Fin n) (lam : ι → ℝ) (t : ℝ) (D : SectorData m)
  (U : Rows m (Coord n)) (p : Fin m → ℝ)

theorem quad_stationaryMatrix :
    quad (stationaryMatrix z₀ L K e lam D U) (coords x) =
      Secant.homogeneous z₀ x L K e lam + slack D U 0 x - penalty U x := by
  rw [stationaryMatrix, quad_symmetrize, quad_minus, quad_plus, quad_homMatrix,
    quad_correctionMatrix, quad_gaugeMatrix _ _ _ x _ (lin_translation_re x) (lin_translation_im x)]
  simp only [slack, Pi.zero_apply, zero_add, penalty]

theorem quad_exclusionMatrix :
    quad (exclusionMatrix z₀ L K e lam t D U p) (lift x) =
      Secant.polynomial z₀ x L K e lam t + slack D U p x - penalty U x := by
  have hu : lin (affine 0 (translation n false)) (lift x) = (∑ i, x i).re := by
    rw [lift, lin_affine, zero_add, lin_translation_re]
  have hv : lin (affine 0 (translation n true)) (lift x) = (∑ i, x i).im := by
    rw [lift, lin_affine, zero_add, lin_translation_im]
  rw [exclusionMatrix, quad_symmetrize, quad_minus, quad_plus, quad_polyMatrix,
    quad_correctionMatrix, quad_gaugeMatrix _ _ _ x _ hu hv]
  simp only [Rows.shift, lift, lin_affine, zero_add, slack, penalty]

end Erdos1045.SecantMatrix
