module

public import Diameter.Defs
public import Diameter.IntervalPi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Diameter.BuildAfterWordCycle

@[expose] public section

namespace Erdos1045.QI

/-- Verify a proposed logarithm interval b by exponentiating its endpoints.
The comparison on the left also certifies positivity of the input. -/
def LogOK (a b : QI) (n : ℕ) : Prop :=
  (point b.lo).ExpOK n ∧ (point b.hi).ExpOK n ∧
  ((point b.lo).exp n).hi ≤ a.lo ∧ a.hi ≤ ((point b.hi).exp n).lo

instance (a b : QI) (n : ℕ) : Decidable (LogOK a b n) := by unfold LogOK; infer_instance

/-- A bracket using monotonicity on the principal interval of sine. -/
def ArcsinOK (a b : QI) (n : ℕ) : Prop :=
  -(pi.lo / 2) ≤ b.lo ∧ b.lo ≤ b.hi ∧ b.hi ≤ pi.lo / 2 ∧
  ((point b.lo).sin n).hi ≤ a.lo ∧ a.hi ≤ ((point b.hi).sin n).lo

instance (a b : QI) (n : ℕ) : Decidable (ArcsinOK a b n) := by unfold ArcsinOK; infer_instance

/-- A bracket using antitonicity on the principal interval of cosine. -/
def ArccosOK (a b : QI) (n : ℕ) : Prop :=
  0 ≤ b.lo ∧ b.lo ≤ b.hi ∧ b.hi ≤ pi.lo ∧
  a.hi ≤ ((point b.lo).cos n).lo ∧ ((point b.hi).cos n).hi ≤ a.lo

instance (a b : QI) (n : ℕ) : Decidable (ArccosOK a b n) := by unfold ArccosOK; infer_instance

def ArctanOK (a b : QI) (n : ℕ) : Prop :=
  -(pi.lo / 2) < b.lo ∧ b.lo ≤ b.hi ∧ b.hi < pi.lo / 2 ∧
  ((point b.lo).cos n).Away ∧ ((point b.hi).cos n).Away ∧
  ((point b.lo).tan n).hi ≤ a.lo ∧ a.hi ≤ ((point b.hi).tan n).lo

instance (a b : QI) (n : ℕ) : Decidable (ArctanOK a b n) := by unfold ArctanOK; infer_instance

variable {a b : QI} {x : ℝ}

theorem Holds.log_of_check (ha : a.Holds x) (n : ℕ) (h : a.LogOK b n) :
    b.Holds (Real.log x) := by
  obtain ⟨hl, hu, h₁, h₂⟩ := h
  have h₃ := ((holds_point b.lo).exp n hl).le_of_hi_le_lo ha h₁
  have h₄ := ha.le_of_hi_le_lo ((holds_point b.hi).exp n hu) h₂
  have hx := (Real.exp_pos _).trans_le h₃
  exact ⟨(Real.le_log_iff_exp_le hx).mpr h₃, (Real.log_le_iff_le_exp hx).mpr h₄⟩

theorem Holds.arcsin_of_check (ha : a.Holds x) (n : ℕ) (h : a.ArcsinOK b n) :
    b.Holds (Real.arcsin x) := by
  obtain ⟨hl, ho, hu, h₁, h₂⟩ := h
  have hl' : -(Real.pi / 2) ≤ (b.lo : ℝ) := by
    have h₀ := (Rat.cast_le (K := ℝ)).mpr hl
    rw [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat] at h₀
    linarith [holds_pi.1]
  have hu' : (b.hi : ℝ) ≤ Real.pi / 2 := by
    have h₀ := (Rat.cast_le (K := ℝ)).mpr hu
    rw [Rat.cast_div, Rat.cast_ofNat] at h₀
    linarith [holds_pi.1]
  have ho' := (Rat.cast_le (K := ℝ)).mpr ho
  have h₃ := Real.arcsin_le_arcsin (((holds_point b.lo).sin n).le_of_hi_le_lo ha h₁)
  have h₄ := Real.arcsin_le_arcsin (ha.le_of_hi_le_lo ((holds_point b.hi).sin n) h₂)
  rw [Real.arcsin_sin hl' (ho'.trans hu')] at h₃
  rw [Real.arcsin_sin (hl'.trans ho') hu'] at h₄
  exact ⟨h₃, h₄⟩

theorem Holds.arccos_of_check (ha : a.Holds x) (n : ℕ) (h : a.ArccosOK b n) :
    b.Holds (Real.arccos x) := by
  obtain ⟨hl, ho, hu, h₁, h₂⟩ := h
  have hl' := (Rat.cast_nonneg (K := ℝ)).mpr hl
  have hu' := (Rat.cast_le.mpr hu).trans holds_pi.1
  have ho' := (Rat.cast_le (K := ℝ)).mpr ho
  have h₃ := Real.arccos_le_arccos (ha.le_of_hi_le_lo ((holds_point b.lo).cos n) h₁)
  have h₄ := Real.arccos_le_arccos (((holds_point b.hi).cos n).le_of_hi_le_lo ha h₂)
  rw [Real.arccos_cos hl' (ho'.trans hu')] at h₃
  rw [Real.arccos_cos (hl'.trans ho') hu'] at h₄
  exact ⟨h₃, h₄⟩

theorem Holds.arctan_of_check (ha : a.Holds x) (n : ℕ) (h : a.ArctanOK b n) :
    b.Holds (Real.arctan x) := by
  obtain ⟨hl, ho, hu, hcl, hcu, h₁, h₂⟩ := h
  have hl' : -(Real.pi / 2) < (b.lo : ℝ) := by
    have h₀ := (Rat.cast_lt (K := ℝ)).mpr hl
    rw [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat] at h₀
    linarith [holds_pi.1]
  have hu' : (b.hi : ℝ) < Real.pi / 2 := by
    have h₀ := (Rat.cast_lt (K := ℝ)).mpr hu
    rw [Rat.cast_div, Rat.cast_ofNat] at h₀
    linarith [holds_pi.1]
  have ho' := (Rat.cast_le (K := ℝ)).mpr ho
  have h₃ := Real.arctan_le_arctan_iff.mpr (((holds_point b.lo).tan n hcl).le_of_hi_le_lo ha h₁)
  have h₄ := Real.arctan_le_arctan_iff.mpr (ha.le_of_hi_le_lo ((holds_point b.hi).tan n hcu) h₂)
  rw [Real.arctan_tan hl' (ho'.trans_lt hu')] at h₃
  rw [Real.arctan_tan (hl'.trans_le ho') hu'] at h₄
  exact ⟨h₃, h₄⟩

end Erdos1045.QI
