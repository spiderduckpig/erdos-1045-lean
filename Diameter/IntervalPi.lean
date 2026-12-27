module

public import Diameter.Defs
public import Diameter.IntervalSeries
public import Diameter.IntervalSqrt
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Erdos1045.QI

/-- Positive and negative cosine values at the two half-angles bracket π. -/
theorem holds_pi_of_cos (a : QI) (n : ℕ) (hu : a.lo ≤ 4) (hl : 0 ≤ a.hi)
    (hc : 0 < ((point (a.lo/2)).cos n).lo) (hd : ((point (a.hi/2)).cos n).hi < 0) :
    a.Holds Real.pi := by
  have h₁ := ((holds_point (a.lo/2)).cos n).pos hc
  have h₂ := (((holds_point (a.hi/2)).cos n).2).trans_lt (Rat.cast_lt_zero.mpr hd)
  rw [Rat.cast_div, Rat.cast_ofNat] at h₁ h₂
  constructor
  · by_contra! h
    have hu' : (a.lo : ℝ) ≤ 4 := by exact_mod_cast hu
    exact (not_le_of_gt h₁) (Real.cos_nonpos_of_pi_div_two_le_of_le
      (by linarith) (by linarith [Real.pi_gt_three]))
  · by_contra! h
    have hl' : 0 ≤ (a.hi : ℝ) := Rat.cast_nonneg.mpr hl
    exact (not_le_of_gt h₂) (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) (by linarith))

/-- An interval of width 10^(-80) containing π. -/
def pi : QI :=
  ⟨314159265358979323846264338327950288419716939937510582097494459230781640628620899 / 10^80,
   314159265358979323846264338327950288419716939937510582097494459230781640628620900 / 10^80⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem holds_pi : pi.Holds Real.pi := by
  apply holds_pi_of_cos pi 80 <;> decide +kernel

/-- Subtract whole periods before enclosing a rational multiple of π. -/
def reducePi (q : ℚ) : ℚ := q - (⌊(q + 1) / 2⌋ : ℤ) * 2

theorem reducePi_eq (q : ℚ) :
    (reducePi q : ℝ) * Real.pi =
      q * Real.pi - (⌊(q + 1) / 2⌋ : ℤ) * (2 * Real.pi) := by
  simp only [reducePi, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, Rat.cast_ofNat]
  ring

def sinPi (q : ℚ) (n : ℕ) : QI := (pi.scale (reducePi q)).sin n

def cosPi (q : ℚ) (n : ℕ) : QI := (pi.scale (reducePi q)).cos n

theorem holds_sinPi (q : ℚ) (n : ℕ) : (sinPi q n).Holds (Real.sin (q * Real.pi)) := by
  have h := (holds_pi.scale (reducePi q)).sin n
  rw [reducePi_eq, Real.sin_sub_int_mul_two_pi] at h
  exact h

theorem holds_cosPi (q : ℚ) (n : ℕ) : (cosPi q n).Holds (Real.cos (q * Real.pi)) := by
  have h := (holds_pi.scale (reducePi q)).cos n
  rw [reducePi_eq, Real.cos_sub_int_mul_two_pi] at h
  exact h

end Erdos1045.QI
