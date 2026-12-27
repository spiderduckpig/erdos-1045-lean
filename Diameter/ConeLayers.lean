module

public import Diameter.ConeBudget
public import Diameter.ConeSector
public import Diameter.ConeFlow

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Real Perimeter

variable {n k : ℕ} [NeZero n] {z : Fin n → ℂ} {R W τ h : ℝ}

/-- Unnormalized second moments at one offset. -/
def realPart (z : Fin n → ℂ) (k : ℕ) : ℝ :=
  ∑ i, ((ratio z k i).re - 1) ^ 2

def imagPart (z : Fin n → ℂ) (k : ℕ) : ℝ :=
  ∑ i, (ratio z k i).im ^ 2

def projectionCost (z : Fin n → ℂ) : ℝ :=
  ∑ k ∈ (layers n).erase 1, weight n k * (1.145 * imagPart z k - 0.455 * realPart z k)

theorem ratio_pos (hi : Function.Injective z) (hk : k ∈ layers n) (i : Fin n) :
    0 < ‖ratio z k i‖ := by
  rw [norm_ratio z hk]
  exact X_pos hi one_pos (mem_layers.mp hk).1 (mem_layers.mp hk).2 i

theorem entropy_eq (z : Fin n → ℂ) (hk : k ∈ layers n) :
    V z 1 k = ∑ i, phi ‖ratio z k i‖ := by
  simp only [norm_ratio z hk]
  rfl

theorem Sector.layer (hs : Sector τ R W h) (hi : Function.Injective z) (hk : k ∈ layers n)
    (hr : ∀ i, ‖ratio z k i‖ ≤ R) (ha : ∀ i, 1 - cos (ratio z k i).arg ≤ h) :
    2 * angular z k - 2 * V z 1 k ≤
      1.145 * imagPart z k - 0.455 * realPart z k + 2 * W * angular z k - τ * V z 1 k := by
  have ht (i : Fin n) := hs.estimate (ratio_pos hi hk i) (hr i) (ha i)
  have he := sum_le_sum (s := univ) fun i _ => ht i
  simp only [mul_sub ‖ratio z k _‖, mul_one, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg,
    sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum] at he
  rw [entropy_eq z hk, angular, imagPart, realPart, sum_sub_distrib]
  simp only [phi, sum_sub_distrib]
  exact he

/-- The geometric tests for all non-edge layers in a single stage. -/
def SectorBounds (z : Fin n → ℂ) (τ : ℝ) (W : ℕ → ℝ) : Prop :=
  ∀ k ∈ (layers n).erase 1, ∃ R h, Sector τ R (W k) h ∧
    (∀ i, ‖ratio z k i‖ ≤ R) ∧ (∀ i, 1 - cos (ratio z k i).arg ≤ h)

def weighted (n : ℕ) (W : ℕ → ℝ) (k : ℕ) : ℝ := weight n k * W k

omit [NeZero n] in
theorem erase_first (hn : 3 ≤ n) (f : ℕ → ℝ) :
    ∑ k ∈ (layers n).erase 1, weight n k * f k =
      (∑ k ∈ layers n, weight n k * f k) - f 1 := by
  have hm : 1 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  rw [sum_erase_eq_sub hm, show weight n 1 = 1 from ite_eq_right (by omega), one_mul]

variable {W₀ : ℕ → ℝ}

theorem SectorBounds.sum (hs : SectorBounds z τ W₀) (hn : 3 ≤ n)
    (hi : Function.Injective z) (hw : W₀ 1 = 1) :
    angularTotal z - 2 * totalEntropy z + 2 * V z 1 1 + τ * (totalEntropy z - V z 1 1) ≤
      projectionCost z + 2 * ∑ k ∈ layers n, weighted n W₀ k * angular z k := by
  have H (k : ℕ) (hk : k ∈ (layers n).erase 1) :
      2 * (weight n k * angular z k) - 2 * (weight n k * V z 1 k) +
        τ * (weight n k * V z 1 k) ≤
      weight n k * (1.145 * imagPart z k - 0.455 * realPart z k) +
        2 * (weight n k * (W₀ k * angular z k)) := by
    obtain ⟨R,h,hsec,hr,ha⟩ := hs k hk
    have h₁ := hsec.layer hi (mem_erase.mp hk).2 hr ha
    linarith only [mul_le_mul_of_nonneg_left h₁ (weight_pos n k).le]
  have hsum := sum_le_sum H
  simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [erase_first hn (angular z), erase_first hn (V z 1),
    erase_first hn (fun k => W₀ k * angular z k), hw, one_mul] at hsum
  simp only [angularTotal, totalEntropy, projectionCost, weighted, mul_assoc (weight n _)]
  linarith only [hsum]

end Erdos1045.Cone
