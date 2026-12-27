module

public import Diameter.Defs
public import Diameter.SecantDirections
public import Diameter.MatrixComparison
import Diameter.BuildGroup0012

/-!
# Geometric rows of the secant matrices

The rows use interleaved real and imaginary coordinates. The affine shift
in the final center row is kept separate from the linear measurements.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant

open SecantMatrix Real

variable {m : ℕ} [NeZero m]

def centerRow (i : Fin m) (b : Bool) : Coord (2 * m) → ℝ :=
  (1 / 2 : ℝ) • (diff (slot i + 1) (slot i) b +
    diff (slot i + 1 + Word.half m) (slot i + Word.half m) b)

/-- The four linear measurements, independent of both the reference point
and the word. -/
def rows (w : Fin (2 * m) → ℂ) (u : Fin m → ℂ) (ε : ℝ) : Rows m (Coord (2 * m)) where
  R i := (-(w (slot i)).re / 2) • diff (slot i) (slot i + Word.half m) false -
    ((w (slot i)).im / 2) • diff (slot i) (slot i + Word.half m) true
  T i := (-(w (slot i)).im / 2) • diff (slot i) (slot i + Word.half m) false +
    ((w (slot i)).re / 2) • diff (slot i) (slot i + Word.half m) true
  Q i := ((u i).re / ε) • centerRow i false + ((u i).im / ε) • centerRow i true
  P i := (-(u i).im / ε) • centerRow i false + ((u i).re / ε) • centerRow i true

/-- Coefficients for either comparison. Use `a₀=v=0` for exclusion. -/
def data (s : Fin (2 * m) → Bool) (τ δ a₀ ε C v : ℝ) : SectorData m where
  ρ := tan ((τ + a₀) / 2)
  k := tan τ + energyError m τ v
  χ := tan (slopeCap τ δ a₀)
  α := crossingCoeff (2 * m) ε C δ a₀ (tan (slopeCap τ δ a₀))
  W := gridWeight
  σ := sign s

variable {w z z₀ x : Fin (2 * m) → ℂ} {u : Fin m → ℂ} {ε C τ δ a₀ v : ℝ}
  {s : Fin (2 * m) → Bool} {θ θ₀ η η₀ p : Fin m → ℝ}

theorem lin_center_re (x : Fin (2 * m) → ℂ) (i : Fin m) :
    lin (centerRow i false) (coords x) = (center x (slot i + 1) - center x (slot i)).re := by
  simp only [centerRow, lin_smul, lin_add, lin_diff_re, center, Complex.sub_re,
    Complex.div_ofNat_re, Complex.add_re]
  ring

theorem lin_center_im (x : Fin (2 * m) → ℂ) (i : Fin m) :
    lin (centerRow i true) (coords x) = (center x (slot i + 1) - center x (slot i)).im := by
  simp only [centerRow, lin_smul, lin_add, lin_diff_im, center, Complex.sub_im,
    Complex.div_ofNat_im, Complex.add_im]
  ring

theorem lin_R (w : Fin (2 * m) → ℂ) (u : Fin m → ℂ) (ε : ℝ)
    (x : Fin (2 * m) → ℂ) (i : Fin m) :
    lin ((rows w u ε).R i) (coords x) = radial w x i := by
  simp only [rows, lin_sub, lin_smul, lin_diff_re, lin_diff_im, radial, matched, diameter,
    Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.conj_re, Complex.conj_im]
  ring

theorem lin_T (w : Fin (2 * m) → ℂ) (u : Fin m → ℂ) (ε : ℝ)
    (x : Fin (2 * m) → ℂ) (i : Fin m) :
    lin ((rows w u ε).T i) (coords x) = tangent w x i := by
  simp only [rows, lin_add, lin_smul, lin_diff_re, lin_diff_im, tangent, matched, diameter,
    Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.conj_re, Complex.conj_im]
  ring

theorem lin_Q (w : Fin (2 * m) → ℂ) (u : Fin m → ℂ) (ε : ℝ)
    (x : Fin (2 * m) → ℂ) (i : Fin m) :
    lin ((rows w u ε).Q i) (coords x) = normal u ε x i := by
  simp only [rows, lin_add, lin_smul, lin_center_re, lin_center_im, normal, increment,
    Complex.div_ofReal_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem lin_P (w : Fin (2 * m) → ℂ) (u : Fin m → ℂ) (ε : ℝ)
    (x : Fin (2 * m) → ℂ) (i : Fin m) :
    lin ((rows w u ε).P i) (coords x) = transverse u ε x i := by
  simp only [rows, lin_add, lin_smul, lin_center_re, lin_center_im, transverse, increment,
    Complex.div_ofReal_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem slack_eq (w : Fin (2 * m) → ℂ) (u : Fin m → ℂ) (τ δ a₀ ε C v : ℝ)
    (s : Fin (2 * m) → Bool) (p : Fin m → ℝ) (x : Fin (2 * m) → ℂ) :
    slack (data s τ δ a₀ ε C v) (rows w u ε) p x =
      sectorTerm τ δ a₀ ε C v (sign s) (radial w x) (tangent w x)
        (normal u ε x) (fun i ↦ p i + transverse u ε x i) := by
  simp only [slack, lin_R, lin_T, lin_Q, lin_P, data, sectorTerm, Nat.cast_mul, Nat.cast_ofNat]

theorem Gauges.matrix_penalty_zero (G : Gauges w x) (F : Frame w u ε C) :
    penalty (rows w u ε) x = 0 := by
  simp only [penalty, lin_T]
  exact G.penalty_zero F

theorem Directions.slack_nonneg (H : Directions s w u ε z θ η 0)
    (H₀ : Directions s w u ε z₀ θ₀ η₀ p) (F : Frame w u ε C)
    (G : Gauges w (z - z₀)) (A : Angles τ δ a₀ θ θ₀ η η₀) (V : Reference v θ₀) :
    0 ≤ slack (data s τ δ a₀ ε C v) (rows w u ε) p (z - z₀) := by
  rw [slack_eq]
  exact H.sector_nonneg H₀ F G A V

end Erdos1045.Secant
