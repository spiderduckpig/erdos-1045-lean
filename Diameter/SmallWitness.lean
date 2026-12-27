module

public import Diameter.SmallFourBound
public import Diameter.Base
public import Mathlib.Data.Fin.VecNotation
import Diameter.BuildAfterBoxSamplesA

@[expose] public section

noncomputable section

namespace Erdos1045.Small

/-- The vertices of an equilateral triangle followed by the three opposite arc midpoints. -/
def six : Fin 6 → ℂ :=
  ![0, 2, ⟨1, Real.sqrt 3⟩, ⟨Real.sqrt 3, 1⟩, ⟨2 - Real.sqrt 3, 1⟩, ⟨1, Real.sqrt 3 - 2⟩]

def sixTable : Fin 6 → Fin 6 → ℝ :=
  ![![0,1,1,1,t,t], ![1,0,1,t,1,t], ![1,1,0,t,t,1],
    ![1,t,t,0,2*t,2*t], ![t,1,t,2*t,0,2*t], ![t,t,1,2*t,2*t,0]]

set_option maxHeartbeats 800000 in
theorem six_dist (i j : Fin 6) : d (six i) (six j) = sixTable i j := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases i <;> fin_cases j <;> norm_num [d_coord, six, sixTable, t] <;> nlinarith

theorem six_feasible : Feasible six := by
  intro i j
  rw [← d_le_iff, six_dist]
  fin_cases i <;> fin_cases j <;> norm_num [sixTable] <;> linarith [t_lt_half]

theorem six_delta : Δ six = 2^33 * t^9 := by
  rw [delta_six]
  simp only [six_dist]
  norm_num [sixTable]
  ring

theorem six_lower : 2^33 * t^9 ≤ M 6 := six_delta ▸ Δ_le_M six_feasible

/-- The first four sites give the extremal kite. -/
def four (i : Fin 4) : ℂ := six (i.castLE (by decide))

theorem four_feasible : Feasible four := fun _ _ => six_feasible _ _

theorem four_delta : Δ four = 4096 * t^2 := by
  rw [delta_four]
  simp only [four, six_dist]
  change 4096 * ((1:ℝ) * 1 * 1 * 1 * t * t) = _
  ring

theorem four_lower : 4096 * t^2 ≤ M 4 := four_delta ▸ Δ_le_M four_feasible

end Erdos1045.Small
