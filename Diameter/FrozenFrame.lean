module

public import Diameter.Defs
public import Diameter.FrozenPair
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Finset Real

variable {ι : Type*} [Fintype ι]

def sizeSq (u : ι → ℂ) : ℝ := ∑ i, ‖u i‖ ^ 2
def realSq (u : ι → ℂ) : ℝ := ∑ i, (u i).re ^ 2
def imagSq (u : ι → ℂ) : ℝ := ∑ i, (u i).im ^ 2
def fourth (u : ι → ℂ) : ℝ := ∑ i, ‖u i‖ ^ 4
def mixed (u v : ι → ℂ) : ℝ := ∑ i, ‖u i‖ ^ 2 * ‖v i‖

theorem sizeSq_eq (u : ι → ℂ) : sizeSq u = realSq u + imagSq u := by
  simp only [sizeSq, sq_norm, sum_add_distrib, realSq, imagSq]

theorem mixed_bound {u v : ι → ℂ} {U V : ℝ} (hu : fourth u ≤ U ^ 2) (hv : sizeSq v ≤ V ^ 2)
    (hU : 0 ≤ U) (hV : 0 ≤ V) : mixed u v ≤ U * V := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖u i‖ ^ 2) (fun i => ‖v i‖)
  simp only [← pow_mul, Nat.reduceMul] at h
  exact h.trans (mul_le_mul ((Real.sqrt_le_iff).mpr ⟨hU, hu⟩)
    ((Real.sqrt_le_iff).mpr ⟨hV, hv⟩) (sqrt_nonneg _) hU)

theorem fourth_bound {u : ι → ℂ} {m H f : ℝ} (h : ∀ i, ‖u i‖ ≤ m)
    (hs : sizeSq u ≤ H) (hm : m ^ 2 * H ≤ f ^ 2) : fourth u ≤ f ^ 2 := by
  calc
    fourth u ≤ ∑ i, m ^ 2 * ‖u i‖ ^ 2 := by
      apply sum_le_sum
      intro i _
      rw [show ‖u i‖ ^ 4 = ‖u i‖ ^ 2 * ‖u i‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h i) 2) (sq_nonneg _)
    _ = m ^ 2 * sizeSq u := (mul_sum _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans hm

/-- Unordered chord ratios, separated into forced, angular and free parts.
The permutation comes from the half turn of the labels. -/
structure Frame (ι : Type*) where
  X : ι → ℂ
  Z : ι → ℂ
  U : ι → ℂ
  flip : Equiv.Perm ι
  forced : ∀ i, X (flip i) = -X i
  angle : ∀ i, Z (flip i) = Z i
  free : ∀ i, U (flip i) = -U i

namespace Frame

variable (f : Frame ι)

def logTerm (i : ι) : ℝ := 2 * log ‖1 + f.X i + (f.Z i + f.U i)‖
def objective : ℝ := ∑ i, f.logTerm i
def model : ℝ := ∑ i, -((f.X i) ^ 2).re
def linear : ℝ := ∑ i, 2 * (f.Z i).re
def cross : ℝ := ∑ i, (f.X i * f.U i).re

def Fits (r : Row) : Prop := ∀ i, r.Admits (f.X i) (f.Z i + f.U i)

theorem paired {r : Row} (hr : r.Valid) (h : f.Fits r) :
    f.objective ≤ ∑ i, r.pairUpper (f.X i) (f.Z i) (f.U i) := by
  have hp (i : ι) : f.logTerm i + f.logTerm (f.flip i) ≤
      2 * r.pairUpper (f.X i) (f.Z i) (f.U i) := by
    have hh := h (f.flip i)
    rw [f.forced, f.angle, f.free, ← sub_eq_add_neg] at hh
    unfold logTerm
    rw [f.forced, f.angle, f.free, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact hr.pair (h i) hh
  have he := sum_le_sum (s := univ) (fun i _ => hp i)
  rw [sum_add_distrib, Equiv.sum_comp f.flip f.logTerm, ← mul_sum, ← two_mul] at he
  exact le_of_mul_le_mul_left he (by norm_num)

theorem upper {r : Row} (hr : r.Valid) (h : f.Fits r) :
    f.objective ≤ f.model + fourth f.X / 2 + f.linear - 2 * f.cross +
      2 / (1 - r.x ^ 2) * (mixed f.X f.Z + r.x * mixed f.X f.U) -
      r.ell * (realSq f.Z + realSq f.U) + r.kap * (imagSq f.Z + imagSq f.U) := by
  apply (f.paired hr h).trans_eq
  simp only [Row.pairUpper, model, fourth, linear, cross, mixed, realSq, imagSq,
    sum_add_distrib, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, ← mul_sum]

/-- After pairing and Cauchy-Schwarz only scalar norm bounds are needed. -/
theorem estimate {r : Row} (hr : r.Valid) (h : f.Fits r) {T E W : ℝ}
    (hX : fourth f.X ≤ T ^ 2) (hZ : sizeSq f.Z ≤ E ^ 2) (hU : sizeSq f.U ≤ W ^ 2)
    (ht : 0 ≤ T) (he : 0 ≤ E) (hw : 0 ≤ W) (hc : f.cross = 0) :
    f.objective ≤ f.model + T ^ 2 / 2 + f.linear +
      2 / (1 - r.x ^ 2) * (T * E + r.x * (T * W)) -
      r.ell * (realSq f.Z + realSq f.U) + r.kap * (imagSq f.Z + imagSq f.U) := by
  have h₀ := f.upper hr h
  rw [hc, mul_zero, sub_zero] at h₀
  have hm := mixed_bound hX hZ ht he
  have hn := mixed_bound hX hU ht hw
  have hp : 0 < 1 - r.x ^ 2 := by nlinarith only [hr.x₀, hr.x₁]
  have hx := hr.x₀
  exact h₀.trans (by gcongr)

end Frame

end Erdos1045.Frozen
