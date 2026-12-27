module

public import Diameter.FourierSpinProduct

/-!
# Norm control in the mean-zero angular chart
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral

open Real Finset
open Tail (ratios realList)
open Frozen (sizeSq)

variable {n : ℕ} [NeZero n] {θ η : ZMod n → ℝ} {S u : ℝ}

structure SpinBounds (θ : ZMod n → ℝ) (S : ℝ) : Prop where
  nonneg : 0 ≤ S
  mean : ∑ i, θ i = 0
  point : ∀ i, |θ i| ≤ 0.034 * S
  energy_eq : energy (realList θ) = S^2
  mass : (n:ℝ)/2 * ∑ i, θ i ^ 2 ≤ 0.509 * S^2

namespace SpinBounds

theorem angle_limit (h : SpinBounds θ S) (hs : S ≤ 0.0625) (i : ZMod n) :
    |θ i| ≤ 0.002125 := (h.point i).trans (by linarith)

theorem tangent_bound (h : SpinBounds η u) :
    sizeSq (ratios (tangent η)) ≤ u^2 := by
  rw [Tail.sizeSq_ratios, tangent_energy, h.mean]
  change energy (realList η) + _ ≤ _
  rw [h.energy_eq]
  linarith only [show 0 ≤ ∑ i, (η i)^2 by positivity]

theorem real_bound (h : SpinBounds η u) :
    sizeSq (ratios (realList η)) ≤ u^2 := by
  rw [Tail.sizeSq_ratios, h.energy_eq]

theorem difference (h : SpinBounds θ S) (k : SpinBounds η u) (hs : S ≤ 0.0625) :
    sizeSq (ratios (velocity θ η) - ratios (tangent η)) ≤ (0.005 * u)^2 := by
  have hu := k.nonneg
  refine (sizeSq_two (by norm_num : (0:ℝ) ≤ 0.002125) (by positivity : 0 ≤ 0.034*u)
    k.nonneg h.nonneg k.tangent_bound h.real_bound
    (velocity_pointwise (h.angle_limit hs) k.point)).trans ?_
  have hS := h.nonneg
  apply pow_le_pow_left₀ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hs hu, hu]

theorem speed (h : SpinBounds θ S) (k : SpinBounds η u) (hs : S ≤ 0.0625) :
    sizeSq (ratios (velocity θ η)) ≤ (1.005 * u)^2 := by
  have hu := k.nonneg
  have hh := sizeSq_sum (by positivity : 0 ≤ 0.005 * u) hu (h.difference k hs) k.tangent_bound
  rwa [sub_add_cancel, show 0.005*u + u = 1.005*u by ring] at hh

theorem accel_bound (h : SpinBounds θ S) (k : SpinBounds η u) (hs : S ≤ 0.0625)
    (hu : u ≤ 1) : sizeSq (ratios (accel θ η)) ≤ (0.1:ℝ)^2 := by
  have hu₀ := k.nonneg
  have hb : 0 ≤ 0.034*u := by positivity
  refine (sizeSq_two hb hb (by positivity : 0 ≤ 1.005 * u) hu₀
    (h.speed k hs) k.real_bound (accel_pointwise θ k.point)).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  linarith only [pow_le_pow_left₀ hu₀ hu 2]

end SpinBounds

end Erdos1045.Spectral
