module

public import Diameter.Defs
public import Diameter.FrozenRadial
public import Diameter.ConeBudget
public import Diameter.ConeRadius
import Diameter.BuildAfterBoxWindow

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real Finset
open Cone (Budget Localized ratio edgeAngle)
open Perimeter (V layers mem_layers)

theorem cos_fourth {x : ℝ} (hx : 0 ≤ x) : (1 - x ^ 2 / 12) * x ^ 2 ≤ 2 * (1 - cos x) := by
  have h : 1 - cos x = 2 * sin (x / 2) ^ 2 := by
    linarith only [cos_two_mul (x / 2), sin_sq_add_cos_sq (x / 2),
      congrArg cos (show 2 * (x / 2) = x by ring)]
  rw [h]
  linarith only [mul_le_mul_of_nonneg_left (sin_ge_sub_cube (by positivity : 0 ≤ x / 2)) hx,
    sq_nonneg (sin (x / 2) - x / 2)]

variable {N D H U T Z μ τ : ℝ}

theorem localized_angle (hb : Budget N D H U T Z μ) (hl : Localized D H U T Z)
    (ht : 0 ≤ τ) (ht' : τ ≤ π) (hD : 2 * N * (1 - cos τ) ≤ D) :
    τ ≤ 0.078 ∧ N * τ ^ 2 ≤ 1.001 * D := by
  have hn : 0 < N := by linarith only [hb.order]
  have h₁ : τ ≤ 0.078 := by
    by_contra! he
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0.078) ht' he.le
    have hv : 0.006 ≤ 2 * (1 - cos τ) := by
      linarith only [hc, cos_fourth (by norm_num : (0 : ℝ) ≤ 0.078)]
    linarith only [mul_le_mul_of_nonneg_left hv hn.le, hb.order, hl.deficit, hD]
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht h₁ 2) (sq_nonneg τ)
  have h₃ : τ ^ 2 ≤ 1.001 * (2 * (1 - cos τ)) := by
    linarith only [h₂, cos_fourth ht, sq_nonneg τ]
  exact ⟨h₁, by linarith only [mul_le_mul_of_nonneg_left h₃ hn.le, hD]⟩

theorem localized_product (hb : Budget N D H U T Z μ) (hl : Localized D H U T Z) :
    D * U ≤ 0.0353 := by
  have h₀ := hb.nonneg
  have h₁ := hb.entropy
  have h₂ : 0.506 * D + 1.97 * U ≤ 0.375 := by linarith only [hl.trade, hb.inclusion]
  linarith only [pow_le_pow_left₀ (by positivity) h₂ 2, sq_nonneg (0.506 * D - 1.97 * U)]

variable {n m : ℕ} [NeZero n] [NeZero m]

omit [NeZero n] in
theorem small_angle (hb : Budget n D H U T Z μ) (hl : Localized D H U T Z)
    (ht : 0 ≤ τ) (ht' : τ ≤ π) (hD : 2 * (n : ℝ) * (1 - cos τ) ≤ D) :
    SmallAngle n U τ := by
  obtain ⟨h₁,h₂⟩ := localized_angle hb hl ht ht' hD
  exact ⟨ht, h₁, by linarith only [mul_le_mul_of_nonneg_right h₂ hb.entropy,
    localized_product hb hl]⟩

def edges (z : Fin (2 * m) → ℂ) : Edges (2 * m) where
  R := ratio z 1
  flip := Equiv.addRight (Word.half m)
  opposite i := (Box.half_ne_self i).symm

theorem edge_budget {z : Fin (2 * m) → ℂ} (hn : 128 ≤ 2 * m)
    (hi : Function.Injective z) (ho : BoundaryOrder z) (hf : Feasible z)
    (hl : Localized D (edgeAngle z) (V z 1 1) T Z) :
    EdgeBudget (edges z) (V z 1 1) := by
  have hn' : 2 ≤ 2 * m := by omega
  have hk : 1 ∈ layers (2 * m) := mem_layers.mpr ⟨by omega, by omega⟩
  have hr := Cone.edge_radius hn' hi hl.entropy.le
  refine ⟨by exact_mod_cast hn, hl.entropy.le, fun i => (hr i).2.le, ?_, ?_, hl.edge⟩
  · rw [Cone.entropy_eq z hk, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hp := Cone.ratio_pos hi hk i
    exact (Cone.sq_deviation_le hp (hr i).2.le).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Cone.phi_nonneg hp))
  · have he : Tail.mean (edges z).r = OddCase.sideRadius z := by
      change ((2 * m : ℕ) : ℝ)⁻¹ * (∑ i, ‖ratio z 1 i‖) = _
      rw [Cone.first_length hn' z, inv_mul_cancel_left₀ (NeZero.ne _)]
    rw [he]
    exact Cone.perimeter_budget hn ho hf

end Erdos1045.Frozen
