module

public import Diameter.FiltersEnergy
public import Diameter.IntervalPi
import Diameter.BuildAfterIntervalAngles

@[expose] public section

namespace Erdos1045.Filters.Grid

open Real Box

/-- Integer grid for weights and cosines. -/
def unit : ℕ := 10 ^ 12

def piI : QI :=
  ⟨31415926535897932384626433 / 10 ^ 25, 31415926535897932384626434 / 10 ^ 25⟩

theorem piI_holds : piI.Holds Real.pi :=
  QI.holds_pi.weaken (by decide +kernel)

def fits (r : ℤ) (a : QI) : Bool :=
  decide (r - 1 ≤ a.floorLo unit ∧ a.ceilHi unit ≤ r + 1)

theorem fits_sound {r : ℤ} {a : QI} {x : ℝ} (h : fits r a = true) (ha : a.Holds x) :
    |(r : ℝ) - unit * x| ≤ 1 := by
  obtain ⟨hl, hu⟩ := of_decide_eq_true h
  have hl' : (r : ℝ) - 1 ≤ a.floorLo unit := by exact_mod_cast hl
  have hu' : (a.ceilHi unit : ℝ) ≤ r + 1 := by exact_mod_cast hu
  obtain ⟨h₀, h₁⟩ := ha.scaled unit
  rw [abs_le]
  constructor <;> linarith

def qCos (n j : ℕ) : QI :=
  (piI.scale (QI.reducePi (2 * (j : ℚ) / n))).cos 34

theorem qCos_holds (n j : ℕ) : (qCos n j).Holds (Real.cos (2 * j / (n : ℝ) * Real.pi)) := by
  have h := (piI_holds.scale (QI.reducePi (2 * (j : ℚ) / n))).cos 34
  rw [QI.reducePi_eq, Real.cos_sub_int_mul_two_pi] at h
  push_cast at h
  exact h

theorem cos_wave {n : ℕ} (hn : 0 < n) (l d : ℕ) :
    Real.cos (Box.wave n l d) = Real.cos (2 * ((l * d % n : ℕ) : ℝ) / n * Real.pi) := by
  have h : ((l * d % n : ℕ) : ℝ) + (n : ℝ) * ((l * d / n : ℕ) : ℝ) = l * (d : ℝ) := by
    exact_mod_cast Nat.mod_add_div (l * d) n
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have ha : Box.wave n l d = 2 * ((l * d % n : ℕ) : ℝ) / n * Real.pi +
      ((l * d / n : ℕ) : ℝ) * (2 * Real.pi) := by
    unfold Box.wave Box.angle
    push_cast
    field_simp
    linear_combination h.symm
  rw [ha, Real.cos_add_nat_mul_two_pi]

def qSin (n j : ℕ) : QI :=
  ((piI.scale ((j : ℚ) / n)).sin 34).round (10 ^ 23)

theorem qSin_holds (n j : ℕ) : (qSin n j).Holds (Real.sin (Box.angle n j)) := by
  have h := ((piI_holds.scale ((j : ℚ) / n)).sin 34).round (10 ^ 23) (by decide)
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_mul_eq_mul_div] at h
  exact h

def halfAngle (n : ℕ) : QI := piI.scale (1 / (2 * (n : ℚ)))

def amp (n : ℕ) : QI := ((halfAngle n).tan 20).scale n

theorem amp_holds (n : ℕ) (h : ((halfAngle n).cos 20).Away) :
    (amp n).Holds (Box.amplitude n) := by
  have ha := ((piI_holds.scale (1 / (2 * (n : ℚ)))).tan 20 h).scale n
  simp only [Rat.cast_natCast, Rat.cast_div, Rat.cast_one, Rat.cast_mul,
    Rat.cast_ofNat, div_mul_eq_mul_div, one_mul] at ha
  exact ha

def den (n l : ℕ) : QI :=
  (qSin n (l - 1) * qSin n (l + 1)).scale n

def num (n l : ℕ) : QI :=
  (qSin n 1).sq.scale (((l : ℚ) - 1) * ((n : ℚ) - l - 1))

def qGamma (n l : ℕ) : QI := num n l / den n l

theorem qGamma_holds {n l : ℕ} (hl : Box.active n l) (hd : (den n l).Away) :
    (qGamma n l).Holds (Box.gamma n l) := by
  have ha := (qSin_holds n 1).sq.scale (((l : ℚ) - 1) * ((n : ℚ) - l - 1))
  have hb := ((qSin_holds n (l - 1)).mul (qSin_holds n (l + 1))).scale (n : ℚ)
  have h := ha.div hb hd
  rw [Box.gamma, ite_eq_left hl]
  simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_sub, Rat.cast_one,
    Box.angle, Nat.cast_one, one_mul, ← mul_assoc] at h ⊢
  exact h

def qWeight (n scale l : ℕ) : QI :=
  ((amp n).sq * qGamma n l).scale (8 * (scale : ℚ))

noncomputable def weight (n scale l : ℕ) : ℝ :=
  8 * (scale : ℝ) * (Box.amplitude n ^ 2 * Box.gamma n l)

def weightCheck (n scale l : ℕ) (r : ℤ) : Bool :=
  if Box.active n l then decide (den n l).Away && fits r (qWeight n scale l)
  else decide (r = 0)

theorem weightCheck_sound {n scale l : ℕ} {r : ℤ}
    (ha : ((halfAngle n).cos 20).Away)
    (h : weightCheck n scale l r = true) :
    |(r : ℝ) - unit * weight n scale l| ≤ 1 := by
  unfold weightCheck at h
  split at h
  next hl =>
    rw [Bool.and_eq_true] at h
    obtain ⟨hd, hr⟩ := h
    have hq := ((amp_holds n ha).sq.mul
      (qGamma_holds hl (of_decide_eq_true hd))).scale (8 * (scale : ℚ))
    rw [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] at hq
    exact fits_sound hr hq
  next hl =>
    have hr : r = 0 := of_decide_eq_true h
    simp [weight, hr, Box.gamma, hl]

/-- The two tables have n entries each. The unused frequencies carry zero weight. -/
structure Tables where
  weights : List ℤ
  cosines : List ℤ

def Tables.w (t : Tables) (l : ℕ) := t.weights.getD l 0
def Tables.c (t : Tables) (j : ℕ) := t.cosines.getD j 0

def tablesCheck (n scale : ℕ) (t : Tables) : Bool :=
  decide ((halfAngle n).cos 20).Away &&
  (List.range n).all fun i => weightCheck n scale i (t.w i) && fits (t.c i) (qCos n i)

theorem tablesCheck_sound {n scale : ℕ} {t : Tables}
    (h : tablesCheck n scale t = true) {i : ℕ} (hi : i < n) :
    |(t.w i : ℝ) - unit * weight n scale i| ≤ 1 ∧
    |(t.c i : ℝ) - unit * Real.cos (2 * i / (n : ℝ) * Real.pi)| ≤ 1 := by
  rw [tablesCheck, Bool.and_eq_true] at h
  obtain ⟨ha, hchecks⟩ := h
  have hi' := List.all_eq_true.mp hchecks i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true] at hi'
  obtain ⟨hw, hc⟩ := hi'
  exact ⟨weightCheck_sound (of_decide_eq_true ha) hw, fits_sound hc (qCos_holds _ _)⟩

end Erdos1045.Filters.Grid
