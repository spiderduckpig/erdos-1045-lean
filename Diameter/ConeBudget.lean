module

public import Diameter.ConeField
public import Diameter.ConeBootstrap
public import Diameter.OddScale
public import Diameter.ProjectionDirichlet
import Diameter.BuildAfterConeFlow

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Real Perimeter
open scoped Fin.NatCast

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

/-- The exact accounting identity, including the half weight on an even diameter layer. -/
theorem log_identity (hn : 2 ≤ n) (hi : Function.Injective z) :
    logRatio z + ((n : ℝ) - 1) / n * deficit z = angularTotal z - 2 * totalEntropy z := by
  have he : logRatio z = 2 * ∑ k ∈ layers n, weight n k * (Y z 1 k - V z 1 k) := by
    simpa only [logRatio, layers, one_pow, one_mul] using OddCase.log_Δ_eq_Y_sub_V hi one_pos
  have hz : angularTotal z = 2 * ∑ k ∈ layers n,
      weight n k * (Y z 1 k + deficit z / n) :=
    congrArg (fun x : ℝ => 2 * x) (sum_congr rfl fun k hk => by rw [angular_eq z hk])
  rw [he, hz, totalEntropy]
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul,
    Projection.Bridge.sum_weights hn]
  ring

theorem entropy_inclusion (hn : 3 ≤ n) (hi : Function.Injective z) :
    V z 1 1 ≤ totalEntropy z := by
  have h1 : 1 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  have hw : weight n 1 = 1 := by rw [weight, ite_eq_right (by omega)]
  have hp (k : ℕ) (hk : k ∈ layers n) : 0 ≤ weight n k * V z 1 k :=
    mul_nonneg (weight_pos n k).le (V_nonneg hi one_pos (mem_layers.mp hk).1 (mem_layers.mp hk).2)
  simpa only [hw, one_mul, totalEntropy] using single_le_sum hp h1

/-- The secant error for the perimeter estimate. -/
theorem secant_error {N : ℝ} (hn : 128 ≤ N) :
    N^2 * ((cos (π / (2 * N)))⁻¹ - 1) ≤ 1.235 := by
  have hn' : 0 < N := by linarith
  let x := π / (2 * N)
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 0.013 := (div_le_iff₀ (by positivity : 0 < 2 * N)).mpr (by linarith [pi_lt_d2])
  have hcos := one_sub_sq_div_two_le_cos (x := x)
  have hc : 0.9999 ≤ cos x := by nlinarith only [hcos, (sq_le_sq₀ hx (by norm_num)).mpr hx']
  have hc' : 0 < cos x := by linarith
  have he : N * x = π / 2 := by unfold x; field_simp
  have hp : π ^ 2 ≤ 3.1416 ^ 2 := (sq_le_sq₀ pi_pos.le (by norm_num)).mpr pi_lt_d4.le
  have h : N^2 * (1 - cos x) ≤ 1.235 * cos x := by
    nlinarith only [mul_le_mul_of_nonneg_left hcos (sq_nonneg N), congrArg (· ^ 2) he, hp, hc]
  change N ^ 2 * ((cos x)⁻¹ - 1) ≤ _
  apply le_of_mul_le_mul_right _ hc'
  rw [mul_assoc, sub_mul, inv_mul_cancel₀ hc'.ne', one_mul]
  exact h

theorem perimeter_budget (hn : 128 ≤ n) (ho : BoundaryOrder z) (hf : Feasible z) :
    (n : ℝ)^2 * (OddCase.sideRadius z - 1) ≤ 1.235 := by
  have h := OddCase.sideRadius_le (by omega : 2 ≤ n) ho hf
  exact (mul_le_mul_of_nonneg_left (sub_le_sub h (le_refl 1)) (sq_nonneg _)).trans
    (secant_error (by exact_mod_cast hn))

variable {m : ℕ} [NeZero m] {x : Fin (2*m) → ℂ}

theorem opposite_regular (i : Fin (2*m)) :
    regular (2*m) (i + (m : Fin (2*m))) = -regular (2*m) i := by
  have he : (m : Fin (2*m)) = Word.half m :=
    Fin.ext (Fin.val_cast_of_lt (by have := NeZero.pos m; omega))
  rw [he, Word.regular_add_half]

theorem deficit_nonneg (hf : Feasible x) : 0 ≤ deficit x := by
  apply le_trans _ (alignment_ge_norm norm_regular opposite_regular)
  apply mul_nonneg (by positivity)
  exact sum_nonneg fun i _ => by linarith [hf i (i + (m : Fin (2*m)))]

omit [NeZero n] in
theorem deficit_upper (hg : Word.Gauge z) : deficit z ≤ (n : ℝ)^2 := by
  rw [deficit_eq]
  nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) hg.2.2.le]

/-- A feasible ordered polygon beating the specified trial satisfies
every scalar input preceding the prefix and two multiplier trades. -/
theorem budget_of_polygon (hn : 128 ≤ 2*m) (hf : Feasible x) (hi : Function.Injective x)
    (ho : BoundaryOrder x) (hg : Word.Gauge x) (ht : 0.224 ≤ logRatio x) :
    Budget ((2*m : ℕ) : ℝ) (deficit x) (edgeAngle x) (V x 1 1)
      (totalEntropy x) (angularTotal x) (logRatio x) := by
  refine ⟨by exact_mod_cast hn, deficit_nonneg hf, deficit_upper hg, ?_, ?_, ?_,
    entropy_inclusion (by omega) hi, ht, log_identity (by omega) hi⟩
  · exact mul_nonneg (by positivity) (angular_nonneg x 1)
  · rw [edge_eq (by omega : 2 ≤ 2*m)]
    exact add_le_add (perimeter_budget hn ho hf) le_rfl
  · exact V_nonneg hi one_pos (by omega) (by omega)

end Erdos1045.Cone
