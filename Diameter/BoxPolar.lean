module

public import Diameter.Defs
public import Diameter.BoxSpectral
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Diameter.BuildAfterConvexSmallRead

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Real

theorem polar {n : ℕ} [NeZero n] (f : Fin n → ℝ) (l : ℕ) :
    ∃ θ : ℝ, (∑ i, cos (wave n l i.val) * f i) = (n : ℝ) * √(power f l) * cos θ ∧
      (∑ i, sin (wave n l i.val) * f i) = -((n : ℝ) * √(power f l) * sin θ) := by
  let z : ℂ := ⟨∑ i, cos (wave n l i.val) * f i, -(∑ i, sin (wave n l i.val) * f i)⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have he : (n : ℝ) * √(power f l) = ‖z‖ := by
    apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow, sq_sqrt (power_nonneg f l), Complex.sq_norm, Complex.normSq_apply]
    dsimp only [power, z]
    field_simp
  exact ⟨z.arg, by rw [he, Complex.norm_mul_cos_arg],
    by rw [he, Complex.norm_mul_sin_arg]; dsimp only [z]; rw [neg_neg]⟩

end Erdos1045.Box
