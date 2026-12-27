module

public import Diameter.Defs
public import Diameter.SecantJointDefs
import Diameter.BuildAfterSecantJointPair

/-!
# Eliminating the sign of the angular increment

The linear term left after completing a square sums to zero because
the forced normal increment is a common multiple of the sign vector.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant.Joint

open Finset Real

variable {m : ℕ} [NeZero m]

theorem complete {c d s : ℝ} (h : d < c) (hs : s ^ 2 = 1) (A q Q W : ℝ) :
    0 ≤ c * (Q - s * W) ^ 2 - d * Q ^ 2 + c * d / (c - d) * W ^ 2 -
      2 * q * (A * s) * Q + q ^ 2 / (c - d) * (A * s) ^ 2 +
      2 * c * q * A / (c - d) * W := by
  have he : 0 < c - d := sub_pos.mpr h
  apply (div_nonneg (sq_nonneg ((c-d)*Q - c*s*W - q*(A*s))) he.le).trans_eq
  field_simp
  linear_combination (c * d * W ^ 2 + 2 * c * q * A * W) * hs

theorem sum_omega (n : ℝ) (T : Fin m → ℝ) : ∑ i, omega n T i = 0 := by
  have he : (∑ i, T (i+1)) = ∑ i, T i := Equiv.sum_comp (Equiv.addRight 1) T
  simp only [omega, ← mul_sum, sum_sub_distrib, he, sub_self, mul_zero]

private theorem price_nonneg {c d : ℝ} (hd : 0 < d) (h : d < c)
    (A q n a b e : ℝ) (σ R T Q P p : Fin m → ℝ) (hs : ∀ i, σ i ^ 2 = 1)
    (hg : ∀ i, (Q i - σ i * omega n T i) ^ 2 ≤
      a * ((T i ^ 2 + T (i + 1) ^ 2) / 2) +
      b * omega n R i ^ 2 + e * (p i + P i) ^ 2) :
    0 ≤ ∑ i, (c * (a * T i ^ 2 + b * omega n R i ^ 2 + e * (P i + p i) ^ 2) -
      d * Q i ^ 2 + c * d / (c - d) * omega n T i ^ 2 -
      2 * q * (A * σ i) * Q i + q ^ 2 / (c - d) * (A * σ i) ^ 2) := by
  have h₁ := sum_le_sum (s := univ) fun i _ ↦ hg i
  simp only [sum_add_distrib, ← mul_sum, cyclic_sq] at h₁
  have h₂ := sum_nonneg (s := univ) fun i _ ↦ complete h (hs i) A q (Q i) (omega n T i)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_omega, mul_zero, add_zero] at h₂ ⊢
  simp_rw [show ∀ i, p i + P i = P i + p i from fun i ↦ add_comm _ _] at h₁
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ (hd.trans h).le]

variable {s : Fin (2 * m) → Bool} {z : Fin (2 * m) → ℂ} {τ δ c d : ℝ}
  {B U : PairArray (2 * m)}

theorem sector_nonneg (hm : 1 < m) (hd : 0 < d) (h : d < c) (q : ℝ)
    (H : Localized s grid mid z τ δ B U) :
    let y := z - reference s
    0 ≤ sector τ δ c d q (radial grid y) (tangent grid y)
      (normal mid (epsilon m) y) (transverse mid (epsilon m) y)
      (forced s) (transverse mid (epsilon m) (reference s)) := by
  have F := grid_frame m
  have H₁ := F.directions H.contacts
  have H₀ := F.auxiliary (matched_lift (forced s)) (normal_reference hm s)
  have G := H.gauges.sub (gauges_lift (forced s))
  have A := H.rotations.angles_zero F H.contacts H.tau
  have hr := H₁.radial_sub H₀
  have ht := H₁.tangent_sub H₀
  have hr₁ := A.radial_sq hr ht
  have ht₁ := A.energy_le Reference.zero hr ht (G.tangent_zero F)
  simp only [add_zero] at hr₁
  simp only [energyError, zero_mul, zero_div, add_zero] at ht₁
  have hn : 0 < 2 * (m : ℝ) := by positivity
  dsimp only [sector]
  apply add_nonneg
  · exact add_nonneg (mul_nonneg (by positivity)
      (sum_nonneg fun i _ ↦ sub_nonneg.mpr (hr₁ i))) (sub_nonneg.mpr ht₁)
  apply mul_nonneg (by positivity)
  apply price_nonneg hd h (amp m) q _ _ _ _ (sign s) _ _ _ _ _ (sign_sq s)
  intro i
  exact (H₁.project H₀ F i).sq hn F.eps F.cosine (sign_sq s i) A.cap
    (A.bound i) (A.bound _) (A.bound₀ i) (A.bound₀ _)
    (A.left i) (A.right i) (A.left₀ i) (A.right₀ i)
    (hr i) (hr _) (ht i) (ht _)

end Erdos1045.Secant.Joint
