module

public import Diameter.ConeDualLegal
public import Diameter.BoxModel
public import Diameter.PerimeterSplit
public import Diameter.ConeField
import Diameter.BuildAfterFrozenMove

@[expose] public section

namespace Erdos1045.Cone.Dual

open Finset Perimeter Spectral

/-- All numerical checks needed in one dual comparison. -/
structure Verified (n : ℕ) [NeZero n] (w : DualInput)
    (D₀ μ B C₁ C₂ target : ℝ) (priorU : ℕ) (M : ℕ → ℝ) (ang : ℕ → ℕ) (b : Bool) : Prop where
  legal : w.Legal n
  angles : ∀ k ∈ layers n, ang k ≤ 314
  prices : ∀ j, 0 < j → j < n/2 → Simple (angle n j) (M j)
  c₁ : 0 ≤ C₁
  c₂ : 0 ≤ C₂
  first : 2 * (∑ k : ZMod n, Box.gamma n k.val) ≤ Real.pi ^ 2 * C₁
  second : ∀ k : ZMod n, 4 * (n:ℝ)^3 * sine n k.val ^ 2 * Box.gamma n k.val ≤
    C₂ * ((k.val:ℝ) * (n-(k.val:ℝ)))
  scalar : ∀ k ∈ layers n, Scalar (w.real.x n k) (w.real.i n k) (w.real.e n k)
    (w.real.t n k M b) (capRadius n k priorU) (capHeight (ang k))
  matrix : ∀ h ∈ layers n, MatrixCheck n h (w.real.P n h C₂) (w.real.Q n h C₂) (w.real.R n h C₂)
  total : 0 ≤ w.real.d n D₀ C₁ b ∧ 0 ≤ w.real.zeta n ∧ w.real.total n μ B ≤ target

def Step (m : ℕ) [NeZero m] (z : Fin (2*m) → ℂ) : Prop :=
  ∀ {w : DualInput} {D₀ μ B C₁ C₂ target : ℝ} {priorU : ℕ} {M : ℕ → ℝ} {ang : ℕ → ℕ} {b : Bool},
    16 ≤ 2*m → BoundaryOrder z → Optimal z → Word.Gauge z → deficit z ≤ D₀ →
    (priorU ≠ 0 → Perimeter.V z 1 1 ≤ (priorU:ℝ)/10000) → μ ≤ logRatio z →
    (∀ k ∈ layers (2*m), 0 < ang k → ∀ i, |(ratio z k i).arg| ≤ (ang k:ℝ)/100) →
    Verified (2*m) w D₀ μ B C₁ C₂ target priorU M ang b →
    (∀ s : Fin (2*m) → Bool, Word.Anti s → Box.score s ≤ B) →
    (if b then Perimeter.V z 1 1 else deficit z) ≤ target

end Erdos1045.Cone.Dual
