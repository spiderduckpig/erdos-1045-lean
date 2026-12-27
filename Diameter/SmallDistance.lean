module

public import Diameter.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import Diameter.BuildAfterIntervalPotentialDigits

@[expose] public section

noncomputable section

namespace Erdos1045.Small

/-- Squared distance after normalizing the diameter to one. -/
def d (a b : ℂ) : ℝ := ‖a - b‖ ^ 2 / 4

theorem d_nonneg (a b : ℂ) : 0 ≤ d a b := by
  unfold d
  positivity

theorem d_comm (a b : ℂ) : d a b = d b a := by
  unfold d
  rw [norm_sub_rev]

@[simp] theorem d_self (a : ℂ) : d a a = 0 := by simp [d]

theorem d_le_iff (a b : ℂ) : d a b ≤ 1 ↔ ‖a - b‖ ≤ 2 := by
  unfold d
  constructor <;> intro h <;> nlinarith [norm_nonneg (a - b)]

theorem d_one_iff (a b : ℂ) : d a b = 1 ↔ ‖a - b‖ = 2 := by
  unfold d
  constructor <;> intro h <;> nlinarith [norm_nonneg (a - b)]

theorem d_le {n : ℕ} {z : Fin n → ℂ} (hz : Feasible z) (i j : Fin n) :
    d (z i) (z j) ≤ 1 := (d_le_iff _ _).2 (hz i j)

theorem d_coord (a b : ℂ) :
    d a b = ((a.re - b.re) ^ 2 + (a.im - b.im) ^ 2) / 4 := by
  rw [d, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sq, sq]

theorem d_sub (a b c : ℂ) : d (a - c) (b - c) = d a b := by
  simp only [d, sub_sub_sub_cancel_right]

/-- Upper triangular factorization of the ordered objective. -/
theorem delta_tri {n : ℕ} (z : Fin n → ℂ) :
    Δ z = ∏ i, ∏ j, if i < j then ‖z i - z j‖ ^ 2 else 1 := by
  let p := fun i j => if i < j then ‖z i - z j‖ else 1
  have he : ∀ i, (∏ j ∈ Finset.univ.erase i, ‖z i - z j‖) =
      ∏ j, p i j * p j i := by
    intro i
    have hs : Finset.univ.erase i = Finset.univ.filter (fun j => j ≠ i) := by
      ext j
      simp
    rw [hs, Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [p, h, h.ne', not_lt_of_ge h.le]
    · subst j
      simp [p]
    · simp [p, h, h.ne, not_lt_of_ge h.le, norm_sub_rev (z i) (z j)]
  simp only [Δ, he, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun i j => p j i), ← sq, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : i < j <;> simp [p, h]

theorem delta_four (z : Fin 4 → ℂ) :
    Δ z = 4096 * (d (z 0) (z 1) * d (z 0) (z 2) * d (z 0) (z 3) *
      d (z 1) (z 2) * d (z 1) (z 3) * d (z 2) (z 3)) := by
  rw [delta_tri]
  simp (config := { decide := true }) [Fin.prod_univ_four, d]
  ring

theorem delta_six (z : Fin 6 → ℂ) :
    Δ z = 2 ^ 30 * (d (z 0) (z 1) * d (z 0) (z 2) * d (z 0) (z 3) *
      d (z 0) (z 4) * d (z 0) (z 5) * d (z 1) (z 2) * d (z 1) (z 3) *
      d (z 1) (z 4) * d (z 1) (z 5) * d (z 2) (z 3) * d (z 2) (z 4) *
      d (z 2) (z 5) * d (z 3) (z 4) * d (z 3) (z 5) * d (z 4) (z 5)) := by
  rw [delta_tri]
  simp (config := { decide := true }) [Fin.prod_univ_six, d]
  ring

/-- The determinant of the Gram matrix of three displacements in the plane. -/
def gram (x y z p q r : ℝ) : ℝ :=
  4*x*y*z + (x+y-p)*(x+z-q)*(y+z-r) -
    x*(y+z-r)^2 - y*(x+z-q)^2 - z*(x+y-p)^2

private theorem gram_zero_aux (b c e : ℂ) :
    gram (d 0 b) (d 0 c) (d 0 e) (d b c) (d b e) (d c e) = 0 := by
  simp only [gram, d_coord, Complex.zero_re, Complex.zero_im, zero_sub, neg_sq]
  ring

theorem gram_zero (a b c e : ℂ) :
    gram (d a b) (d a c) (d a e) (d b c) (d b e) (d c e) = 0 := by
  have h := gram_zero_aux (b - a) (c - a) (e - a)
  rw [show (0 : ℂ) = a - a by simp] at h
  simpa only [d_sub] using h

end Erdos1045.Small
