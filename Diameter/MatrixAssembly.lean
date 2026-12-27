module

public import Diameter.MatrixForms
public import Diameter.Secant
import Diameter.BuildGroup0005

@[expose] public section

noncomputable section

namespace Erdos1045.SecantMatrix

variable {n : ℕ} {ι : Type*}

/-- The pair block for the logarithmic secant. The imaginary part is the
imaginary part of the reciprocal chord, with no change of sign. -/
def logBlock (z₀ : Fin n → ℂ) (L K : Fin n → Fin n → ℝ) (i j : Fin n) :
    Mat (Coord n) :=
  let a := ((z₀ i - z₀ j)⁻¹).re
  let b := ((z₀ i - z₀ j)⁻¹).im
  pair i j (-L i j * a * a + K i j * b * b)
    ((L i j + K i j) * a * b) (K i j * a * a - L i j * b * b)

/-- The corresponding linear term uses twice the real part of the chord ratio. -/
def logRow (z₀ : Fin n → ℂ) (i j : Fin n) : Coord n → ℝ :=
  let u := (z₀ i - z₀ j)⁻¹
  (2 * u.re) • diff i j false - (2 * u.im) • diff i j true

theorem quad_logBlock (z₀ x : Fin n → ℂ) (L K : Fin n → Fin n → ℝ) (i j : Fin n) :
    quad (logBlock z₀ L K i j) (coords x) =
      K i j * ((x i - x j) / (z₀ i - z₀ j)).im ^ 2 -
      L i j * ((x i - x j) / (z₀ i - z₀ j)).re ^ 2 := by
  simp only [logBlock, quad_pair, div_eq_mul_inv, Complex.mul_re, Complex.mul_im]
  ring

theorem lin_logRow (z₀ x : Fin n → ℂ) (i j : Fin n) :
    lin (logRow z₀ i j) (coords x) = 2 * ((x i - x j) / (z₀ i - z₀ j)).re := by
  simp only [logRow, lin_sub, lin_smul, lin_diff_re, lin_diff_im, div_eq_mul_inv,
    Complex.mul_re]
  ring

/-- The matrix for a single weighted squared length divided by four. -/
def contactBlock (e : ι → Fin n × Fin n) (lam : ι → ℝ) (a : ι) : Mat (Coord n) :=
  pair (e a).1 (e a).2 (lam a / 4) 0 (lam a / 4)

def contactRow (z₀ : Fin n → ℂ) (e : ι → Fin n × Fin n) (lam : ι → ℝ) (a : ι) :
    Coord n → ℝ :=
  let z := Secant.chord z₀ e a
  (lam a * z.re / 2) • diff (e a).1 (e a).2 false +
    (lam a * z.im / 2) • diff (e a).1 (e a).2 true

theorem quad_contactBlock (x : Fin n → ℂ) (e : ι → Fin n × Fin n) (lam : ι → ℝ) (a : ι) :
    quad (contactBlock e lam a) (coords x) = lam a * ‖Secant.chord x e a‖ ^ 2 / 4 := by
  rw [contactBlock, quad_pair, Complex.sq_norm, Complex.normSq_apply, Secant.chord]
  ring

theorem lin_contactRow (z₀ x : Fin n → ℂ) (e : ι → Fin n × Fin n) (lam : ι → ℝ) (a : ι) :
    lin (contactRow z₀ e lam a) (coords x) =
      lam a * ((Secant.chord z₀ e a).re * (Secant.chord x e a).re +
        (Secant.chord z₀ e a).im * (Secant.chord x e a).im) / 2 := by
  simp only [contactRow, lin_add, lin_smul, lin_diff_re, lin_diff_im, Secant.chord]
  ring

variable [Fintype ι]

/-- Homogeneous comparison matrix on the interleaved vertex coordinates. -/
def homMatrix (z₀ : Fin n → ℂ) (L K : Fin n → Fin n → ℝ)
    (e : ι → Fin n × Fin n) (lam : ι → ℝ) : Mat (Coord n) :=
  (∑ i, ∑ j ∈ Finset.Iio i, logBlock z₀ L K i j) - ∑ a, contactBlock e lam a

def linearRow (z₀ : Fin n → ℂ) (e : ι → Fin n × Fin n) (lam : ι → ℝ) : Coord n → ℝ :=
  (∑ i, ∑ j ∈ Finset.Iio i, logRow z₀ i j) - ∑ a, contactRow z₀ e lam a

/-- The homogenizing coordinate is `none` and takes value one. -/
def polyMatrix (z₀ : Fin n → ℂ) (L K : Fin n → Fin n → ℝ)
    (e : ι → Fin n × Fin n) (lam : ι → ℝ) (t : ℝ) : Mat (Option (Coord n)) :=
  border (Real.log (Δ z₀) - t - Secant.contact z₀ e lam) (linearRow z₀ e lam)
    (homMatrix z₀ L K e lam)

theorem quad_homMatrix (z₀ x : Fin n → ℂ) (L K : Fin n → Fin n → ℝ)
    (e : ι → Fin n × Fin n) (lam : ι → ℝ) :
    quad (homMatrix z₀ L K e lam) (coords x) = Secant.homogeneous z₀ x L K e lam := by
  simp only [homMatrix, quad_minus, quad_finset_sum, quad_logBlock, quad_contactBlock,
    Secant.homogeneous, Secant.quadratic, Secant.contactQuad]

theorem lin_linearRow (z₀ x : Fin n → ℂ) (e : ι → Fin n × Fin n) (lam : ι → ℝ) :
    lin (linearRow z₀ e lam) (coords x) =
      Secant.linear z₀ x - Secant.contactLinear z₀ x e lam := by
  simp only [linearRow, lin_sub, lin_sum, lin_logRow, lin_contactRow, Secant.linear,
    Secant.contactLinear]

theorem quad_polyMatrix (z₀ x : Fin n → ℂ) (L K : Fin n → Fin n → ℝ)
    (e : ι → Fin n × Fin n) (lam : ι → ℝ) (t : ℝ) :
    quad (polyMatrix z₀ L K e lam t) (lift x) = Secant.polynomial z₀ x L K e lam t := by
  rw [polyMatrix, lift, quad_border, lin_linearRow, quad_homMatrix]
  rfl

end Erdos1045.SecantMatrix
