module

public import Diameter.MatrixCheck
public import Mathlib.Tactic.NormNum
import Diameter.BuildAfterMatrixSector

@[expose] public section

namespace Erdos1045.SecantMatrix

/-- Each integer `c` specifies the radius-`10⁻⁹` interval around `-c / 10⁹`.
The endpoints here have already been scaled by `-10²⁴`. -/
def gridBox (c : ℤ) : Bounds :=
  ⟨(c-1) * 1000000000000000, (c+1) * 1000000000000000⟩

def grid (w : ℕ) (rows : ℕ → ℕ) (i j : ℕ) : ℤ :=
  signedDigit w (rows (max i j)) (min i j)

theorem grid_symm (w : ℕ) (rows : ℕ → ℕ) (i j : ℕ) : grid w rows i j = grid w rows j i := by
  unfold grid
  rw [max_comm i j, min_comm i j]

theorem gridBox_holds {c : ℤ} {x : ℝ} (h : |1000000000 * x + (c : ℝ)| ≤ 1) :
    (gridBox c).Holds (-((1000000000000 : ℤ) : ℝ)^2 * x) := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  unfold Bounds.Holds gridBox
  norm_num
  constructor <;> linarith only [hl, hu]

/-- Certification of an entire symmetric interval family by finite integer reduction. -/
theorem negDef_of_grid {n k w : ℕ} {Z : ℕ → ℕ → ℤ} {rows : ℕ → ℕ}
    {A : Fin n → Fin n → ℝ} (hs : ∀ i j, A i j = A j i)
    (hA : ∀ i j : Fin n, j ≤ i →
      |1000000000 * A i j + (grid w rows i.val j.val : ℝ)| ≤ 1)
    (h : check n k Z (fun i j => gridBox (grid w rows i j)) = true) : NegDef A := by
  refine negDef_of_check (b := 1000000000000) hs ?_ h
  intro i j
  apply gridBox_holds
  rcases le_total j i with hji | hij
  · exact hA i j hji
  · rw [hs i j, grid_symm]
    exact hA j i hij

end Erdos1045.SecantMatrix
