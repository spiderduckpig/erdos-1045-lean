module

public import Diameter.WordStages
public import Diameter.RegularGridData
public import Diameter.GraphConstantsData

/-!
# Connecting the finite grid tests to the inductive layer bounds
-/

@[expose] public section

namespace Erdos1045.Cone.Plain

open Spectral Perimeter

variable {n m : ℕ} [NeZero n] [NeZero m]

/-- Split prices and the two spectral bounds do not depend on the stage. -/
structure GridChecks (n : ℕ) [NeZero n] : Prop where
  split : ∀ j, 0 < j → j < n / 2 → Simple (Perimeter.angle n j) (RegularGrid.price n j)
  first : 2 * (∑ k : ZMod n, Box.gamma n k.val) ≤ Real.pi ^ 2 * constants1 n
  second : ∀ k : ZMod n, 4 * (n : ℝ) ^ 3 * sine n k.val ^ 2 * Box.gamma n k.val ≤
    constants2 n * ((k.val : ℝ) * (n - (k.val : ℝ)))

/-- Stage-dependent bounds, for the two possible targets. -/
def Rectangles (n : ℕ) : Prop :=
  ∀ j, j < stages n → ∀ b : Bool, ∀ k ∈ layers n,
    let w := (input n j b).real
    Scalar (w.x n k) (w.i n k) (w.e n k) (w.t n k (RegularGrid.price n) b)
      (Dual.capRadius n k (prev n j true)) (Dual.capHeight (angle n j k))

def Matrices (n : ℕ) : Prop :=
  ∀ j, j < stages n → ∀ b : Bool,
    let w := (input n j b).real
    ∀ h ∈ layers n, MatrixCheck n h
      (w.P n h (constants2 n)) (w.Q n h (constants2 n)) (w.R n h (constants2 n))

def Totals (n : ℕ) (B : ℝ) : Prop :=
  ∀ j, j < stages n → ∀ b : Bool,
    let w := (input n j b).real
    0 ≤ w.d n ((prev n j false : ℝ) / 10000) (constants1 n) b ∧ 0 ≤ w.zeta n ∧
      w.total n ((mu0 n : ℝ) / 1000000) B ≤ (target n j b : ℝ) / 10000

theorem ready_of_checks {B : ℝ} (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126)
    (hg : GridChecks n) (hr : Rectangles n) (hm : Matrices n) (ht : Totals n B) :
    Ready n B (constants1 n) (constants2 n) (RegularGrid.price n) := by
  intro j hj b
  exact ⟨legal he hl hu hj b, angle_le he hl hu hj, hg.split,
    constants1_nonneg n, constants2_nonneg n, hg.first, hg.second,
    hr j hj b, hm j hj b, ht j hj b⟩

theorem localizes_of_checks (hl : 16 ≤ 2 * m) (hu : 2 * m ≤ 126)
    (ha : ∀ x : Fin (2 * m) → ℂ, Optimal x → BoundaryOrder x → Word.Gauge x → Angles x)
    (hs : ∀ x : Fin (2 * m) → ℂ, Dual.Step m x)
    (hb : ∀ s : Fin (2 * m) → Bool, Word.Anti s → Box.score s ≤ Box.score (Word.canonical m))
    (hg : GridChecks (2 * m)) (hr : Rectangles (2 * m))
    (hm : Matrices (2 * m)) (ht : Totals (2 * m) (Box.score (Word.canonical m))) :
    Word.Localizes m :=
  localizes hl hu ha hs (ready_of_checks (even_two_mul m) hl hu hg hr hm ht) hb

end Erdos1045.Cone.Plain
