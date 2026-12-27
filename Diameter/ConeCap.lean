module

public import Diameter.ConeField
import Diameter.BuildAfterEvenTrialScore

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Perimeter

def capW (n k : ℕ) (t : ℝ) : ℝ :=
  sin (t * angle n k) / (k * sin (t * angle n 1))

def capE (s x p : ℝ) : ℝ := p * x * (1 - 2 * s) / 2

def capV (s x w w₂ b p : ℝ) : ℝ :=
  (1 - s) * (1/2 + capE s x p ^ 2) - cos (2*b) * (1 - 2*s) * w₂ / 2 -
    2 * sin b * capE s x p * (1 - 2*s) * w - s * w ^ 2 * sin b ^ 2

def capG (s x w b p : ℝ) : ℝ :=
  max ((1-s) * (sin (π*s-b) + capE s x p)) s + s * w * sin b

def capLHS (s x w w₂ H U b p : ℝ) : ℝ :=
  x * (H / 128 / p + p * 0.5002 * (1-s) + √(2 * U * capV s x w w₂ b p)) +
    U * x ^ 2 * capG s x w b p

/-- Scalar sufficient condition for angular localization from the edge budget. -/
def Cap (n k : ℕ) (H U b p : ℝ) : Prop :=
  capLHS (k / (n : ℝ)) (1 / √(k : ℝ)) (capW n k 1) (capW n k 2) H U b p <
    capW n k 1 * sin b

end Erdos1045.Cone
