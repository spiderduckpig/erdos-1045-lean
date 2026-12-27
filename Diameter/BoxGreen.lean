module

public import Diameter.Defs
public import Diameter.BoxModel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Diameter.BuildAfterFourierOpposite

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green

open Real Finset

/-- All grid parameters are indexed by the half-order m. -/
def a (m : ℕ) : ℝ := π / ((2 * m : ℕ) : ℝ)
def b (m : ℕ) : ℝ := π / m
def h (m : ℕ) : ℕ := (m - 1) / 2
def rho (m : ℕ) : ℝ := amplitude (2 * m) / (π / 2)
def scale (m : ℕ) : ℝ := tan (a m) / a m

def K (t : ℝ) : ℝ :=
  -(1 / 2) * cos t * (1 + log (2 * sin t)) + (1 / 2) * (π / 2 - t) * sin t

def P (t : ℝ) : ℝ := cos (3 * t) - 2 * K t
def W (u t : ℝ) : ℝ := max |P t| (u * |sin (3 * t)|)
def F (t x : ℝ) : ℝ := cos t * cot x - sin t * cot x ^ 2

def D (m : ℕ) : ℝ := -(2 * tan (a m) / m) *
  ∑ s ∈ Icc 1 (h m), (s : ℝ) * cot (b m * s)

def starred (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Icc 1 (h m), f j) + if Even m then f (m / 2) / 2 else 0

def err (m j : ℕ) : ℝ := kernel (2 * m) j / scale m - K (b m * j)

/-- Representation by the discrete Green function up to the quarter turn. -/
def Formula (m : ℕ) : Prop :=
  ∀ j : ℕ, j ≤ h m + 1 →
    kernel (2 * m) j = D m * cos (b m * j) +
      tan (a m) * ∑ s ∈ Icc (max 1 j) (h m), F (b m * j) (b m * s)

/-- Interior grid errors, with an asymmetric bound at the singular end. -/
def Bounds (m : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ h m →
    (1 / ((2 * m : ℕ) : ℝ) - b m ^ 2 / 16 * (3 + 28 * cot (b m * j) ^ 2 / 27)) *
        cos (b m * j) ≤ err m j ∧
    err m j ≤ (1 / ((2 * m : ℕ) : ℝ) + 0.126 * b m ^ 2 +
        b m ^ 2 / 432 * cot (b m * j) ^ 2) * cos (b m * j)

end Erdos1045.Box.Green
