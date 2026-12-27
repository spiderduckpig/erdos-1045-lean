module

public import Diameter.ProjectionPenaltyRows

/-!
# The gauge and first-difference constraints in the common quadratic form
-/

@[expose] public section

noncomputable section

namespace Erdos1045.SecantMatrix.Joint

open scoped ComplexConjugate

variable {m : ℕ} [NeZero m]

def penaltyTerm (a : ℚ) (i : Fin m) : Mat (Index m) :=
  (a : ℝ) • square (moveRe i) + (a : ℝ) • square (moveIm i)

def penalty (m : ℕ) [NeZero m] (a : ℚ) : Mat (Index m) :=
  square (xRow (translation m false)) + square (xRow (translation m true)) +
    ∑ i, penaltyTerm a i

theorem penalty_symm (m : ℕ) [NeZero m] (a : ℚ) (i j : Index m) :
    penalty m a i j = penalty m a j i := by
  have he (u : Index m → ℝ) : square u i j = square u j i := mul_comm _ _
  simp only [penalty, Pi.add_apply, Finset.sum_apply, penaltyTerm, Pi.smul_apply, he]

theorem lin_moveRe (y : Fin (2*m) → ℂ) (x : Fin m → ℂ) (g : ℂ) (s : Fin m → ℝ) (i : Fin m) :
    lin (moveRe i) (vector y x g s) =
      ((x (i+1) - x i) * conj (Secant.mid i) / (Secant.epsilon m : ℂ)).re -
        Secant.Joint.amp m * s i := by
  rw [moveRe, lin_sub, lin_fRow, lin_xRow, lin_add, lin_smul, lin_smul,
    lin_diff_re, lin_diff_im, Complex.div_ofReal_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

theorem lin_moveIm (y : Fin (2*m) → ℂ) (x : Fin m → ℂ) (g : ℂ) (s : Fin m → ℝ) (i : Fin m) :
    lin (moveIm i) (vector y x g s) =
      ((x (i+1) - x i) * conj (Secant.mid i) / (Secant.epsilon m : ℂ)).im -
        Secant.Joint.freq g i := by
  rw [moveIm, lin_sub, lin_pRow, lin_xRow, lin_add, lin_smul, lin_smul,
    lin_diff_re, lin_diff_im, Complex.div_ofReal_im, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

theorem penalty_zero (a : ℚ) (y : Fin (2*m) → ℂ)
    {x : Fin m → ℂ} {g : ℂ} {s : Fin m → ℝ}
    (hx : ∑ i, x i = 0)
    (hstep : ∀ i, (x (i + 1) - x i) * conj (Secant.mid i) / (Secant.epsilon m : ℂ) =
      ((Secant.Joint.amp m * s i : ℝ) : ℂ) + (Secant.Joint.freq g i : ℂ) * Complex.I) :
    quad (penalty m a) (vector y x g s) = 0 := by
  simp only [penalty, penaltyTerm, quad_plus, quad_finset_sum, quad_smul, quad_square,
    lin_moveRe, lin_moveIm, lin_xRow, lin_translation_re, lin_translation_im, hx, hstep]
  simp

end Erdos1045.SecantMatrix.Joint
