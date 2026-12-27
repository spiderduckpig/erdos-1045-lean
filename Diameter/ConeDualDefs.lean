module

public import Diameter.ConeEntropy
import Diameter.BuildAfterConvexSmallTrig

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

/-- The full rectangle test of a scalar supporting inequality on one layer. -/
def Scalar (x i e t R H : ℝ) : Prop :=
  ∀ r z : ℝ, 0 < r → r ≤ R → 0 ≤ z → z ≤ H →
    0 ≤ t * phi r + x * (r-1)^2 + (e+2*x) * r * z + (i-x) * r^2 * z * (2-z)

/-- The off-diagonal coefficient includes both symmetric entries. -/
def MatrixCheck (n h : ℕ) (p q r : ℝ) : Prop :=
  if h = 1 then 0 ≤ p+q+r else
  0 ≤ p ∧ 0 ≤ r ∧ (2*h ≠ n → q^2 ≤ 4*p*r)

/-- Coefficients of an individual test. Layer and harmonic indices start at one. -/
structure Dual where
  edge : ℝ
  log : ℝ
  mean : ℝ
  far : ℝ
  proj : ℝ
  xiX : ℕ → ℝ
  xiI : ℕ → ℝ
  radial : ℕ → ℝ
  splits : List (ℕ × ℕ × ℝ)
  boxes : List (ℝ × ℝ × ℝ)

/-- Integer input. All multipliers are divided by 10^13 and the first two
fields of each box entry are divided by 1000. -/
structure DualInput where
  edge : ℕ
  log : ℕ
  mean : ℕ
  far : ℕ
  proj : ℕ
  xiX : ℕ → ℤ
  xiI : ℕ → ℤ
  radial : ℕ → ℕ
  splits : List (ℕ × ℕ × ℕ)
  boxes : List (ℕ × ℕ × ℕ)

def DualInput.real (w : DualInput) : Dual where
  edge := w.edge / (10:ℝ)^13
  log := w.log / (10:ℝ)^13
  mean := w.mean / (10:ℝ)^13
  far := w.far / (10:ℝ)^13
  proj := w.proj / (10:ℝ)^13
  xiX j := w.xiX j / (10:ℝ)^13
  xiI j := w.xiI j / (10:ℝ)^13
  radial j := w.radial j / (10:ℝ)^13
  splits := w.splits.map fun t => (t.1, t.2.1, t.2.2 / (10:ℝ)^13)
  boxes := w.boxes.map fun t => (t.1 / (1000:ℝ), t.2.1 / (1000:ℝ), t.2.2 / (10:ℝ)^13)

end Erdos1045.Cone
