module

public import Diameter.Defs
public import Diameter.FrozenRMS
public import Diameter.FrozenStep
import Diameter.BuildGroup0119

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Finset Real
open Tail (mean mean_add mean_sub mean_mul mean_const mean_le)

variable {n : ℕ}

/-- Edge ratios and the opposite-edge permutation. -/
structure Edges (n : ℕ) where
  R : Fin n → ℂ
  flip : Equiv.Perm (Fin n)
  opposite : ∀ i, i ≠ flip i

namespace Edges

variable (e : Edges n)

def r (i : Fin n) := ‖e.R i‖
def u (i : Fin n) := (e.r i + e.r (e.flip i)) / 2 - 1
def v (i : Fin n) := (e.r i - e.r (e.flip i)) / 2
def prod (i : Fin n) := e.r i * e.r (e.flip i)
def charge (i : Fin n) := e.r i - (e.R i).re

theorem flip_mean (g : Fin n → ℝ) : mean (fun i => g (e.flip i)) = mean g := by
  rw [mean, mean, Equiv.sum_comp e.flip g]

theorem pair_le (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) (i : Fin n) :
    g i + g (e.flip i) ≤ ∑ j, g j := by
  rw [← sum_pair (e.opposite i)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hg j)

theorem uv_sq (i : Fin n) :
    e.u i ^ 2 + e.v i ^ 2 = ((e.r i - 1) ^ 2 + (e.r (e.flip i) - 1) ^ 2) / 2 := by
  unfold u v
  ring

theorem prod_eq (i : Fin n) : e.prod i = (1 + e.u i) ^ 2 - e.v i ^ 2 := by
  unfold u v prod
  ring

end Edges

structure EdgeBudget (e : Edges n) (U : ℝ) : Prop where
  order : 128 ≤ (n : ℝ)
  entropy : U ≤ 0.20
  radius : ∀ i, e.r i ≤ 1.8
  sumsq : ∑ i, (e.r i - 1) ^ 2 ≤ 3.1 * U
  perimeter : (n : ℝ) ^ 2 * (mean e.r - 1) ≤ 1.235
  angle : (n : ℝ) * ∑ i, e.charge i ≤ 1.985

variable {e : Edges n} {U : ℝ}

theorem radius_fourth {x : ℝ} (h₀ : 0 ≤ x) (h : x ≤ 1.8) :
    x ^ 4 ≤ 1 + 4 * (x - 1) + 9.9 * (x - 1) ^ 2 := by
  have h₁ : x ^ 2 + 2 * x + 3 ≤ 9.9 := by linarith only [pow_le_pow_left₀ h₀ h 2, h]
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (x - 1))]

namespace EdgeBudget

theorem npos (h : EdgeBudget e U) : (0 : ℝ) < n := by linarith only [h.order]

theorem uv (h : EdgeBudget e U) (i : Fin n) : e.u i ^ 2 + e.v i ^ 2 ≤ 1.55 * U := by
  rw [e.uv_sq]
  linarith only [(e.pair_le (fun j => (e.r j - 1) ^ 2) (fun _ => sq_nonneg _) i).trans h.sumsq]

theorem sq (h : EdgeBudget e U) :
    mean (fun i => (e.r i - 1) ^ 2) ≤ 3.1 * U / (n : ℝ) := by
  rw [mean, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right h.sumsq h.npos.le

theorem v_sq (h : EdgeBudget e U) : mean (fun i => e.v i ^ 2) ≤ 3.1 * U / (n : ℝ) := by
  have h₀ (i : Fin n) : e.v i ^ 2 ≤ 0.5 * ((e.r i - 1) ^ 2 + (e.r (e.flip i) - 1) ^ 2) := by
    linarith only [e.uv_sq i, sq_nonneg (e.u i)]
  have h₁ := mean_le h₀
  rw [mean_mul, mean_add, e.flip_mean (fun i => (e.r i - 1) ^ 2)] at h₁
  linarith only [h₁, h.sq]

theorem p_le (h : EdgeBudget e U) {p : ℝ} {i : Fin n}
    (hp : p = (n : ℝ) * ((e.R i).re - (e.R (e.flip i)).re) / 2) :
    |p| ≤ (n : ℝ) * |e.v i| + 1.985 / 2 := by
  have hn := h.npos
  have hc (j : Fin n) : 0 ≤ e.charge j := sub_nonneg.mpr (Complex.re_le_norm _)
  have hb := (mul_le_mul_of_nonneg_left (e.pair_le e.charge hc i) hn.le).trans h.angle
  have h₁ := mul_nonneg hn.le (hc i)
  have h₂ := mul_nonneg hn.le (hc (e.flip i))
  have h₃ := mul_le_mul_of_nonneg_left (le_abs_self (e.v i)) hn.le
  have h₄ := mul_le_mul_of_nonneg_left (neg_le_abs (e.v i)) hn.le
  unfold Edges.charge Edges.v at *
  exact abs_le.mpr ⟨by linarith only [h₂, hb, h₄, hp], by linarith only [h₁, hb, h₃, hp]⟩

variable [NeZero n]

theorem fourth (h : EdgeBudget e U) : mean (fun i => e.r i ^ 4) ≤ 1.049 := by
  have h₁ := mean_le (fun i => radius_fourth (norm_nonneg (e.R i)) (h.radius i))
  change mean (fun i => e.r i ^ 4) ≤
    mean (fun i => 1 + 4 * (e.r i - 1) + 9.9 * (e.r i - 1) ^ 2) at h₁
  rw [mean_add, mean_add, mean_mul, mean_mul, mean_sub, mean_const] at h₁
  have h₂ : mean e.r - 1 ≤ 1.235 / 128 ^ 2 := by
    apply le_trans _ (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1.235)
      (by norm_num : (0 : ℝ) < 128 ^ 2) (pow_le_pow_left₀ (by norm_num) h.order 2))
    exact (le_div_iff₀ (pow_pos h.npos 2)).mpr (by rw [mul_comm]; exact h.perimeter)
  have h₃ : 3.1 * U / (n : ℝ) ≤ 3.1 * 0.20 / 128 :=
    (div_le_iff₀ h.npos).mpr (by linarith only [h.order, h.entropy])
  linarith only [h₁, h₂, h.sq.trans h₃]

theorem prod_rms (h : EdgeBudget e U) : RMS e.prod 1.025 := by
  have h₀ (i : Fin n) : e.prod i ^ 2 ≤ 0.5 * (e.r i ^ 4 + e.r (e.flip i) ^ 4) := by
    unfold Edges.prod
    linarith only [sq_nonneg (e.r i ^ 2 - e.r (e.flip i) ^ 2)]
  have h₁ := mean_le h₀
  rw [mean_mul, mean_add, e.flip_mean (fun i => e.r i ^ 4)] at h₁
  exact ⟨by norm_num, by linarith only [h₁, h.fourth]⟩

end EdgeBudget

end Erdos1045.Frozen
