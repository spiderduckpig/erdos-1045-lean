module

public import Diameter.Defs
public import Diameter.StationaryCenterRange
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Uniqueness and numerical output of a stationary selection -/

@[expose] public section

namespace Erdos1045.Stationary

variable {m : ℕ} [NeZero m]

namespace Selected

/-- The isolation ball determines the entire selected witness. -/
theorem center_injective : Function.Injective (fun r : Selected m => r.center) := by
  intro p q hc
  have hr := p.root_eq_of_center_eq hc
  cases p
  cases q
  cases hc
  cases hr
  rfl

/-- The exact first twenty digits for the normalized logarithm of the
selected product, without assuming a global comparison. -/
theorem log_digits (r : Selected m) :
    ⌊Real.log (r.value / ((2*m:ℕ):ℝ)^(2*m)) * 10^20⌋₊ =
      GridTrial.targetNum (2*m) := by
  obtain ⟨ha,hb⟩ := r.log_bounds
  simp only [GridTrial.target, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
    Rat.cast_ofNat] at ha hb
  rw [← add_div] at hb
  have hp : 0 < (10:ℝ)^20 := by positivity
  have hlo := (div_lt_iff₀ hp).mp ha
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hlo.le)).mpr
    ⟨hlo.le, (lt_div_iff₀ hp).mp hb⟩

/-- A feasible reference already gives the strict lower bound for the maximum. -/
theorem log_lower_M (r : Selected m) :
    (GridTrial.target (2*m) : ℝ) < Real.log (M (2*m) / ((2*m:ℕ):ℝ)^(2*m)) := by
  have hp : 0 < ((2*m:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by decide) (NeZero.pos m))
  exact r.log_bounds.1.trans_le (Real.log_le_log (div_pos r.value_pos (pow_pos hp _))
    (div_le_div_of_nonneg_right r.value_le (pow_pos hp _).le))

end Selected

namespace Proposal

theorem realized_iff_unique (p : Proposal m) :
    p.Realized ↔ ∃! r : Selected m, r.center = p.center := by
  refine ⟨?_, fun h => h.exists⟩
  rintro ⟨r,hr⟩
  exact ⟨r,hr,fun q hq => Selected.center_injective (hq.trans hr.symm)⟩

end Proposal

end Erdos1045.Stationary
