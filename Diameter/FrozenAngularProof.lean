module

public import Diameter.Defs
public import Diameter.FrozenPeak

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real Finset
open Tail (grid realList ratios)
open Erdos1045.Spectral (angleField angle_bounds angle_linear)

variable {m : ℕ} [NeZero m] {θ : Fin (2 * m) → ℝ} {τ : ℝ}

namespace AngleData

theorem cosine (ha : AngleData θ τ) :
    (1 - τ ^ 2 / 12) * aD θ ≤ ((2 * m : ℕ) : ℝ) * ∑ i, (1 - cos (θ i)) := by
  have hl (i : Fin (2 * m)) :
      (1 - τ ^ 2 / 12) * θ i ^ 2 ≤ 2 * (1 - cos (θ i)) := by
    have hu := cos_fourth (abs_nonneg (θ i))
    have hh := pow_le_pow_left₀ (abs_nonneg _) (ha.peak i) 2
    rw [sq_abs] at hh
    rw [cos_abs, sq_abs] at hu
    linarith only [hu, mul_le_mul_of_nonneg_right hh (sq_nonneg (θ i))]
  have he := Finset.sum_le_sum (s := univ) (fun i _ => hl i)
  rw [← mul_sum, ← mul_sum] at he
  unfold aD
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (2*m))]

theorem linear (ha : AngleData θ τ) :
    (∑ p, 2 * (ratios (angleField (grid θ)) p).re) ≤
      -(1 - 1 / 128) * (1 - τ ^ 2 / 12) * aD θ := by
  let N := ((2 * m : ℕ) : ℝ)
  let U := ∑ i, (1 - cos (θ i))
  have hn : 128 ≤ N := by
    have := ha.order
    unfold N
    exact_mod_cast (show 128 ≤ 2 * m by omega)
  have hu : 0 ≤ U := sum_nonneg (fun i _ => sub_nonneg.mpr (cos_le_one _))
  have hs : (∑ i, (1 - cos (grid θ i))) = U :=
    Tail.sum_grid (fun i => 1 - cos (θ i))
  rw [← mul_sum, Tail.sum_ratios _ Complex.re (by simp), angle_linear, hs]
  change 2 * (- (N - 1) * U / 2) ≤ _
  have h := ha.cosine
  change _ ≤ N * U at h
  linarith only [h, mul_le_mul_of_nonneg_right hn hu]

theorem components (ha : AngleData θ τ) :
    (√(cos τ ^ 2 * aS θ ^ 2 - aD θ / 2) - τ * √(aD θ) / 2 ≤
      √(realSq (ratios (angleField (grid θ))))) ∧
    (√(imagSq (ratios (angleField (grid θ)))) ≤ √(aD θ / 2) + τ * aS θ) ∧
    sizeSq (ratios (angleField (grid θ))) ≤ ((1 + 1.4 * τ) * aS θ) ^ 2 := by
  rw [Tail.realSq_ratios, Tail.imagSq_ratios, Tail.sizeSq_ratios]
  apply angle_bounds ha.pos ha.cap (fun i => ha.peak _) _ (aS₀ θ) (aS_sq θ).symm _ ha.deficit
  · exact (Tail.sum_grid (fun i => sin (θ i))).trans ha.mean
  · rw [aD, ← Tail.sum_grid (fun i => θ i ^ 2)]
    rfl

end AngleData

end Erdos1045.Frozen
