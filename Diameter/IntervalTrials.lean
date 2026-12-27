module

public import Diameter.Defs
public import Diameter.IntervalWitness
import Diameter.BuildAfterSecantRootPrices16

@[expose] public section

namespace Erdos1045.GridTrial

variable {n : ℕ}

/-- The same rational grid works for feasibility and the strict product bound. -/
theorem witness_bound (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) :
    Feasible ((witness n).points n) ∧
      Real.exp (target n : ℝ) < Δ ((witness n).points n) / (n : ℝ)^n :=
  (passes he hl hu).trial

theorem exp_lt (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) :
    Real.exp (target n : ℝ) < M n / (n : ℝ)^n :=
  (passes he hl hu).exp_lt

theorem log_lt (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) :
    (target n : ℝ) < Real.log (M n / (n : ℝ)^n) :=
  (passes he hl hu).log_lt

theorem thresholds (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) :
    (236 / 1000 : ℚ) < target n ∧ cone n < target n := by
  obtain ⟨m, rfl⟩ := he
  have hlo : 8 ≤ m := by omega
  have hhi : m ≤ 63 := by omega
  interval_cases m <;> decide +kernel

theorem cone_lt (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) :
    (coneNum n : ℝ) / 10^6 < Real.log (M n / (n : ℝ)^n) := by
  have h := ((Rat.cast_lt (K := ℝ)).mpr (thresholds he hl hu).2).trans (log_lt he hl hu)
  simpa only [cone, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] using h

theorem uniform_lt (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) :
    (0.236 : ℝ) < Real.log (M n / (n : ℝ)^n) := by
  have h := ((Rat.cast_lt (K := ℝ)).mpr (thresholds he hl hu).1).trans (log_lt he hl hu)
  norm_num at h ⊢
  exact h

theorem optimal_lt {z : Fin n → ℂ} (hz : Optimal z)
    (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) :
    (target n : ℝ) < Real.log (Δ z / (n : ℝ)^n) := by
  rw [hz.2]
  exact log_lt he hl hu

end Erdos1045.GridTrial
