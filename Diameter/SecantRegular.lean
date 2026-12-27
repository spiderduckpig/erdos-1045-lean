module

public import Diameter.Defs
public import Diameter.SecantDirections
public import Diameter.SecantCaps

/-!
# The regular reference frame

The vertices are indexed by `Fin (2*m)`, with half-period representatives
at slots `0,…,m-1`. The edge-midpoint phase is a half-step from the first
vertex of the edge.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant

open Real
open scoped ComplexConjugate

variable {n m : ℕ} [NeZero n] [NeZero m]

theorem grid_injective : Function.Injective (grid (m := n)) :=
  Spectral.w_injective.comp (ZMod.finEquiv n).injective

@[simp] theorem norm_grid (i : Fin n) : ‖grid i‖ = 1 := Spectral.norm_w _

theorem grid_add (i j : Fin n) : grid (i + j) = grid i * grid j := by
  rw [grid, grid, grid, map_add, Spectral.w_add]

theorem grid_phase (i : Fin n) :
    grid i = Spectral.phase n i.val * Spectral.phase n i.val := by
  rw [← Spectral.w_natCast, ← finEquiv_val i, ZMod.natCast_zmod_val, grid]

theorem grid_half : grid (Word.half m) = -1 := by
  rw [grid_phase, Word.val_half, ← Spectral.phase_add, ← two_mul, Spectral.phase_self]

theorem grid_opposite (j : Fin (2 * m)) : grid (j + Word.half m) = -grid j := by
  rw [grid_add, grid_half, mul_neg_one]

theorem grid_one (n : ℕ) [NeZero n] :
    grid (1 : Fin n) = Spectral.phase n 1 * Spectral.phase n 1 := by
  rw [grid, map_one, ← Spectral.w_natCast, Nat.cast_one]

def step (m : ℕ) : ℝ := π / (2 * m)

def epsilon (m : ℕ) : ℝ := sin (step m) / m

def cosine (m : ℕ) : ℝ := cos (step m)

def mid (i : Fin m) : ℂ := grid (slot i) * Spectral.phase (2 * m) 1

theorem step_pos (m : ℕ) [NeZero m] : 0 < step m := by
  have h : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  unfold step
  positivity

theorem step_le (m : ℕ) [NeZero m] : step m ≤ π / 2 := by
  have h : 1 ≤ (m : ℝ) := by exact_mod_cast NeZero.pos m
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)

theorem epsilon_pos (m : ℕ) [NeZero m] : 0 < epsilon m :=
  div_pos (sin_pos_of_pos_of_lt_pi (step_pos m)
    ((step_le m).trans_lt (by linarith only [Real.pi_pos]))) (by exact_mod_cast NeZero.pos m)

theorem cosine_nonneg (m : ℕ) [NeZero m] : 0 ≤ cosine m :=
  cos_nonneg_of_mem_Icc ⟨by linarith only [step_pos m, Real.pi_pos], step_le m⟩

theorem phase_one (m : ℕ) [NeZero m] :
    Spectral.phase (2 * m) 1 = (cosine m : ℂ) + ((m : ℂ) * epsilon m) * Complex.I := by
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have he : m * epsilon m = sin (step m) := by rw [epsilon, mul_div_cancel₀ _ h]
  rw [Spectral.phase, Nat.cast_one, mul_one, Nat.cast_mul, Nat.cast_ofNat, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← step, ← he]
  simp only [cosine, Complex.ofReal_mul, Complex.ofReal_natCast]

@[simp] theorem norm_mid (i : Fin m) : ‖mid i‖ = 1 := by
  rw [mid, norm_mul, norm_grid, Spectral.norm_phase, one_mul]

private theorem unit_mul_conj {a : ℂ} (ha : ‖a‖ = 1) : a * conj a = 1 := by
  rw [Complex.mul_conj', ha]
  simp

theorem grid_frame (m : ℕ) [NeZero m] :
    Frame (grid (m := 2 * m)) mid (epsilon m) (cosine m) := by
  refine ⟨epsilon_pos m, cosine_nonneg m, norm_grid, norm_mid, grid_opposite, ?_, ?_⟩
  · intro i
    rw [mid, map_mul, ← mul_assoc, unit_mul_conj (norm_grid _), one_mul, phase_one,
      map_add, Complex.conj_ofReal, map_mul, map_mul, map_natCast, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, sub_eq_add_neg]
  · intro i
    rw [mid, grid_add, grid_one, map_mul]
    calc
      _ = (grid (slot i) * conj (grid (slot i))) *
          (Spectral.phase (2 * m) 1 * conj (Spectral.phase (2 * m) 1)) *
          Spectral.phase (2 * m) 1 := by ring
      _ = _ := by rw [unit_mul_conj (norm_grid _), unit_mul_conj (Spectral.norm_phase _ _),
        one_mul, one_mul, phase_one]

/-- The prescribed alternating center increment, in the normalization
`A = n tan (π / (2n))`, exactly cancels the regular midpoint loss. -/
theorem amplitude (m : ℕ) [NeZero m] :
    epsilon m * (2 * m * tan (step m / 2)) = 2 * (1 - cosine m) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hp : 0 < cos (step m / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith only [step_pos m, Real.pi_pos],
      by linarith only [step_le m, Real.pi_pos]⟩
  have he : sin (step m) * tan (step m / 2) = 1 - cos (step m) := by
    conv_lhs => lhs; rw [← mul_div_cancel₀ (step m) (by norm_num : (2 : ℝ) ≠ 0), sin_two_mul]
    conv_rhs => rhs; arg 1; rw [← mul_div_cancel₀ (step m) (by norm_num : (2 : ℝ) ≠ 0)]
    rw [cos_two_mul, tan_eq_sin_div_cos]
    field_simp
    linarith only [sin_sq_add_cos_sq (step m / 2)]
  rw [epsilon, cosine]
  calc
    _ = 2 * (sin (step m) * tan (step m / 2)) := by field_simp
    _ = _ := by rw [he]

end Erdos1045.Secant
