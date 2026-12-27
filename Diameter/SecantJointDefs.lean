module

public import Diameter.Defs
public import Diameter.SecantReference
import Diameter.BuildAfterMatrixOrder16Link

/-!
# A common quadratic comparison across words

The variables are a displacement, a half-periodic center field, one
complex coefficient and the vector of signs. The implications in
'Valid' are linear constraints, so matrix tests may incorporate them
by subtracting positive multiples of their squared residuals.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant.Joint

open Finset Real
open scoped ComplexConjugate

variable {m : ℕ} [NeZero m]

def amp (m : ℕ) : ℝ := 2 * m * tan (step m / 2)

def freq (g : ℂ) (i : Fin m) : ℝ := 2 * (g * mid i).im

def shift (x : Fin m → ℂ) (i : Fin (2 * m)) : ℂ := x (halfIndex i)

def ratio {n : ℕ} [NeZero n] (x : Fin n → ℂ) (i j : Fin n) : ℂ :=
  (x i - x j) / (grid i - grid j)

def pair (l k D ae ao : ℝ) (X Y E O : ℂ) : ℝ :=
  -(X ^ 2).re + D * ‖X‖ ^ 2 - 2 * (X * Y).re -
    l * Y.re ^ 2 + k * Y.im ^ 2 + ae * ‖E‖ ^ 2 + ao * ‖O‖ ^ 2

def pairs (l k D : PairArray (2 * m)) (ae ao : ℝ)
    (x : Fin m → ℂ) (y : Fin (2 * m) → ℂ) : ℝ :=
  ∑ i, ∑ j ∈ Iio i, pair (l i j) (k i j) (D i j) ae ao
    (ratio (shift x) i j) (ratio y i j) (ratio (diameter y) i j) (ratio (center y) i j)

def sector (τ δ c d q : ℝ) (R T Q P f p : Fin m → ℝ) : ℝ :=
  let n := 2 * (m : ℝ)
  let χ := tan (slopeCap τ δ 0)
  let α := crossingCoeff n (epsilon m) (cosine m) δ 0 χ
  (2 * (0.6 : ℝ) * n) * (∑ i, (tan (τ / 2) ^ 2 * T i ^ 2 - R i ^ 2)) +
  (tan τ ^ 2 * energy gridWeight T - energy gridWeight R) +
  (2 / n) * (∑ i,
    (c * (α ^ 2 * n ^ 2 / 0.4 * T i ^ 2 +
      χ ^ 2 / 0.03 * omega n R i ^ 2 + χ ^ 2 / 0.57 * (P i + p i) ^ 2) -
     d * Q i ^ 2 + c * d / (c - d) * omega n T i ^ 2 -
     2 * q * f i * Q i + q ^ 2 / (c - d) * f i ^ 2))

def form (τ δ c d q ae ao : ℝ) (l k D : PairArray (2 * m))
    (y : Fin (2 * m) → ℂ) (x : Fin m → ℂ) (g : ℂ) (σ : Fin m → ℝ) : ℝ :=
  let R := radial grid y
  let T := tangent grid y
  pairs l k D ae ao x y +
    sector τ δ c d q R T (normal mid (epsilon m) y) (transverse mid (epsilon m) y)
      (fun i ↦ amp m * σ i) (freq g) -
    (2 * (m : ℝ) - 1) * (∑ i, (R i ^ 2 + T i ^ 2)) - gauge y T

def Valid (τ δ c d q ae ao : ℝ) (l k D : PairArray (2 * m)) (U : PairArray m) : Prop :=
  ∀ (y : Fin (2 * m) → ℂ) (x : Fin m → ℂ) (g : ℂ) (σ : Fin m → ℝ),
    ∑ i, x i = 0 →
    (∀ i, (x (i + 1) - x i) * conj (mid i) / (epsilon m : ℂ) =
      ((amp m * σ i : ℝ) : ℂ) + (freq g i : ℂ) * Complex.I) →
    form τ δ c d q ae ao l k D y x g σ ≤ ∑ i, ∑ j, U i j * σ i * σ j

end Erdos1045.Secant.Joint
