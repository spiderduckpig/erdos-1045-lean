module

public import Diameter.ConeDualMatrix
public import Diameter.WordBoxes

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.Dual

open Finset Perimeter Spectral

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {w : Dual} {C₂ D₀ : ℝ}

theorem matrix_sum (w : Dual) (hn : 4 ≤ n) (z : Fin n → ℂ) (C₂ : ℝ) :
    (∑ h ∈ layers n, w.matrixTerm z C₂ h) =
      w.proj / 2 * cov z 2 1 (-1) +
      (∑ h ∈ layers n, w.radial h * rowX z h (n/2)) -
      w.sCoef n C₂ * Word.tangentEnergy z + w.vCoef * Word.centerEnergy z -
      ∑ h ∈ layers n, ∑ k ∈ layers n, w.signedRows z h k := by
  have h₂ : 2 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  have hs : (∑ h ∈ layers n, w.sWeight n h C₂ * rowI z h (n/2)) =
      w.sCoef n C₂ * Word.tangentEnergy z := by
    simp only [sWeight, Word.tangentEnergy, ite_mul, zero_mul, ← sum_filter,
      mul_assoc (w.sCoef n C₂), ← Finset.mul_sum]
  have hv : (∑ h ∈ layers n, w.vWeight n h * covY z h) =
      w.vCoef * Word.centerEnergy z := by
    simp only [vWeight, Word.centerEnergy, ite_mul, zero_mul, ← sum_filter,
      mul_assoc w.vCoef, ← Finset.mul_sum]
  simp only [matrixTerm_eq, sum_add_distrib, sum_sub_distrib, sum_ite_eq', h₂, ite_true, hs, hv]

theorem signed_bound (hn : 4 ≤ n) (hg : Word.Gauge z)
    (hmat : ∀ h ∈ layers n, MatrixCheck n h (w.P n h C₂) (w.Q n h C₂) (w.R n h C₂)) :
    (n:ℝ)/2 * (∑ k ∈ layers n, w.signedLayer z k) ≤
      (∑ k ∈ layers n, w.xiX k) * constantCost z + w.proj / 2 * cov z 2 1 (-1) +
      (∑ h ∈ layers n, w.radial h * rowX z h (n/2)) -
      w.sCoef n C₂ * Word.tangentEnergy z + w.vCoef * Word.centerEnergy z := by
  have h : 0 ≤ ∑ h ∈ layers n, w.matrixTerm z C₂ h :=
    sum_nonneg fun k hk => (hmat k hk).apply hn z
  rw [matrix_sum w hn] at h
  rw [signed_rows_sum w hn hg]
  linarith only [h]

theorem radial_sum (hn : 4 ≤ n) (he : Even n) (hf : Feasible z)
    (h₀ : 0 ≤ deficit z) (hd : deficit z ≤ D₀) (hw : w.Legal n) :
    (∑ h ∈ layers n, w.radial h * rowX z h (n/2)) ≤
      (∑ h ∈ layers n, w.radial h) * (2*D₀ / (n:ℝ)^2) * (deficit z / 2) := by
  rw [mul_assoc, Finset.sum_mul]
  exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    (radial_le hn he hf h₀ hd hk) (hw.radial k)

end Erdos1045.Cone.Dual
