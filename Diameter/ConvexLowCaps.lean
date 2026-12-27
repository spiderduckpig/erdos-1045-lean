module

public import Diameter.ConvexLow
public import Diameter.WordLowData
import Diameter.BuildAfterIntervalLowCaps

/-!
# Bounds for the comparison at orders twelve and fourteen

The final stage controls the two budgets. Its hypotheses already give
the interior layer angles, before the final budget improvement.
-/

@[expose] public section

namespace Erdos1045.Cone.Low

private theorem last_budgets {n : ℕ} (hn : n = 12 ∨ n = 14) :
    (Word.Low.row n).D = (priorD n (stages n) : ℚ) / 10000 ∧
    (Word.Low.row n).U = (priorU n (stages n) : ℚ) / 10000 ∧
    priorU n (stages n) ≠ 0 := by
  rcases hn with rfl | rfl <;> decide +kernel

private theorem last_angles {n k : ℕ} (hn : n = 12 ∨ n = 14)
    (hk : 2 ≤ k) (hk' : k < n / 2) :
    0 < ang n (stages n - 1) k ∧
    Word.Low.angle n k = (ang n (stages n - 1) k : ℚ) / 100 := by
  rcases hn with rfl | rfl <;> norm_num at hk' <;>
    interval_cases k <;> decide +kernel

variable {m k : ℕ} [NeZero m] {z : Fin (2*m) → ℂ}

private theorem optimal_prior (hn : 2*m = 12 ∨ 2*m = 14) (ho : BoundaryOrder z)
    (hg : Word.Gauge z) (hz : Optimal z) {j : ℕ} (hj : j ≤ stages (2*m)) :
    Prior z j := by
  refine prior_all hn (ready hn) ho hz hg ?_ hj
  rcases (show m = 6 ∨ m = 7 by omega) with rfl | rfl
  · exact lower12 z hz
  · exact lower14 z hz

theorem budgets (hn : 2*m = 12 ∨ 2*m = 14) (ho : BoundaryOrder z)
    (hg : Word.Gauge z) (hz : Optimal z) :
    alignment z (regular (2*m)) ≤ ((Word.Low.row (2*m)).D : ℝ) ∧
    Perimeter.V z 1 1 ≤ ((Word.Low.row (2*m)).U : ℝ) := by
  obtain ⟨hd, hu, hp⟩ := last_budgets hn
  have h := optimal_prior hn ho hg hz le_rfl
  simpa only [hd, hu, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, deficit] using
    And.intro h.1 (h.2 hp)

theorem middle (hn : 2*m = 12 ∨ 2*m = 14) (ho : BoundaryOrder z)
    (hg : Word.Gauge z) (hz : Optimal z) (hk : 2 ≤ k) (hk' : k < m)
    (i : Fin (2*m)) : |(ratio z k i).arg| ≤ (Word.Low.angle (2*m) k : ℝ) := by
  have hj : stages (2*m) - 1 < stages (2*m) := by
    rcases hn with h | h <;> rw [h] <;> decide
  have hl : k ∈ Perimeter.layers (2*m) := Perimeter.mem_layers.mpr ⟨by omega, by omega⟩
  obtain ⟨ha, he⟩ := last_angles hn hk (by omega)
  have h := optimal_prior hn ho hg hz hj.le
  simpa only [he, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
    h.angles hn hj ho hg hz k hl ha i

end Erdos1045.Cone.Low
