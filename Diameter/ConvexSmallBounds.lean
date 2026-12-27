module

public import Diameter.ConeField
import Diameter.BuildAfterEvenTrial

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.SmallCaps

open Real Perimeter

/-- Sufficient upper bounds on each side of the arc. The outer maximum can be
controlled on the full circle, or with a supporting line at the first excluded edge. -/
structure Ceiling (P Q F s t d sz cz sg cg M : ℝ) : Prop where
  nonneg : 0 ≤ M
  inner : t*(P*sz+F) + Q*d - t*Q*cz ≤ M
  outer : s*√(P*P+Q*Q) + Q*d - s*F ≤ M ∨
    P*cg ≤ Q*sg ∧ s*(P*sg+Q*cg) + Q*d - s*F ≤ M

def spread (P Q F A J l h d : ℝ) : ℝ :=
  ((P*P+Q*Q)*A+Q*Q*J)*(1/2)+F*F*A -
    (P*P*J*(1/2)+2*Q*F*l*h+Q*Q*h*d)

def arcU (n k : ℕ) := sin (angle n k) / sin (angle n 1)
def arcU₂ (n k : ℕ) := sin (angle n (2*k)) / sin (angle n 2)

def radiusTop (n : ℕ) : ℝ := 1 / cos (π/(2*n))
def deviationTop (n : ℕ) (D : ℝ) := ((n : ℝ)*n*(radiusTop n - 1) + D)/n

/-- Checked, real-valued sufficient condition for a centered angular test. -/
def Sufficient (n k : ℕ) (D U b L : ℝ) : Prop :=
  let h := arcU n k
  let d := h / n
  let s := (k : ℝ)/n
  let l := 1-2*s
  let t := 1-s
  let A := k*t
  let J := l*arcU₂ n k
  let P := cos b
  let Q := sin b + 2*L*d
  let F := L*l
  let V := spread P Q F A J l h d
  ∃ M : ℝ,
    Ceiling P Q F s t d (sin (angle n (k-1))) (cos (angle n (k-1)))
      (sin (angle n (k+1))) (cos (angle n (k+1))) M ∧
    deviationTop n D / (2*L) + radiusTop n * max (A-h*d) 0 * L +
      √(2*U*max V 0) + M*U + D/((n : ℝ)*n)*h*sin b < h*sin b

end Erdos1045.Cone.SmallCaps

