module

public import Diameter.StationaryCertificate
public import Diameter.IntervalComplex
public import Diameter.Regular
import Diameter.BuildAfterIntervalInverse

/-! # Regular directions for the rotation gauge -/

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary.Grid

variable {n : ℕ}

def withinUnit (a : QI) (v : ℤ) : Bool := decide
  ((v : ℚ) - 1 ≤ 10^48 * a.lo ∧ 10^48 * a.hi ≤ (v : ℚ) + 1)

theorem withinUnit_sound {a : QI} {v : ℤ} {x : ℝ} (ha : a.Holds x)
    (hv : withinUnit a v = true) : |10^48 * x - (v : ℝ)| ≤ 1 := by
  have hr : (v : ℚ) - 1 ≤ 10^48 * a.lo ∧ 10^48 * a.hi ≤ (v : ℚ) + 1 :=
    of_decide_eq_true hv
  have hl : (v : ℝ) - 1 ≤ 10^48 * (a.lo : ℝ) := by exact_mod_cast hr.1
  have hu : 10^48 * (a.hi : ℝ) ≤ (v : ℝ) + 1 := by exact_mod_cast hr.2
  exact abs_le.mpr ⟨by linarith only [hl, ha.1], by linarith only [hu, ha.2]⟩

def q (i : Fin n) : ℚ := 2 * i.val / n

theorem holds_regular (i : Fin n) (terms : ℕ) :
    (CQI.cisPi (q i) terms).Holds (regular n i) := by
  have he : regular n i = Complex.exp (((q i * Real.pi : ℝ) : ℂ) * Complex.I) := by
    rw [regular_eq_exp]
    congr 1
    unfold q
    push_cast
    ring
  rw [he]
  exact CQI.holds_cisPi (q i) terms

def checkDirections (W : Directions n) (terms : ℕ) : Bool :=
  onFin fun i =>
    withinUnit (CQI.cisPi (q i) terms).re (W i false) &&
    withinUnit (CQI.cisPi (q i) terms).im (W i true)

theorem nearby_of_check {W : Directions n} {terms : ℕ}
    (h : checkDirections W terms = true) : Nearby W (regular n) := by
  intro i b
  have hi := onFin_sound h i
  rw [Bool.and_eq_true] at hi
  cases b
  · exact withinUnit_sound (holds_regular i terms).1 hi.1
  · exact withinUnit_sound (holds_regular i terms).2 hi.2

end Erdos1045.Stationary.Grid
