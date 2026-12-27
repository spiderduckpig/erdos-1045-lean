module

public import Diameter.MatrixCertificate
public import Diameter.Interval
public import Mathlib.Data.Rat.Floor
import Diameter.BuildAfterMatrixComparison

@[expose] public section

namespace Erdos1045.SecantMatrix

/-- Round a closed rational interval outwards to integer endpoints. -/
def roundOut (I : QI) : Bounds := ⟨⌊I.lo⌋, ⌈I.hi⌉⟩

theorem roundOut_holds {I : QI} {x : ℝ} (h : I.Holds x) : (roundOut I).Holds x := by
  have hl : (↑((⌊I.lo⌋ : ℤ) : ℚ) : ℝ) ≤ (I.lo : ℝ) := Rat.cast_le.mpr (Int.floor_le I.lo)
  have hu : (I.hi : ℝ) ≤ (↑((⌈I.hi⌉ : ℤ) : ℚ) : ℝ) := Rat.cast_le.mpr (Int.le_ceil I.hi)
  rw [Rat.cast_intCast] at hl hu
  exact ⟨hl.trans h.1, h.2.trans hu⟩

/-- A single rounding after the factor's square scale has been applied. -/
def scaledBounds (b : ℤ) (I : QI) : Bounds := roundOut (I.scale (-((b : ℚ)^2)))

theorem scaledBounds_holds (b : ℤ) {I : QI} {x : ℝ} (h : I.Holds x) :
    (scaledBounds b I).Holds (-((b : ℝ)^2) * x) := by
  have h' := roundOut_holds (h.scale (-((b : ℚ)^2)))
  rw [Rat.cast_neg, Rat.cast_pow, Rat.cast_intCast] at h'
  exact h'

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem negDef_of_intervals [DecidableEq ι] {A : ι → ι → ℝ} {I : ι → ι → QI}
    {Z : ι → κ → ℤ} {b : ℤ} (hs : ∀ i j, A i j = A j i)
    (hI : ∀ i j, (I i j).Holds (A i j))
    (h : Passes Z (fun i j => scaledBounds b (I i j))) : NegDef A :=
  negDef_of_passes hs (fun i j => scaledBounds_holds b (hI i j)) h

theorem negDef_of_lower_intervals [LinearOrder ι] {A : ι → ι → ℝ} {I : ι → ι → QI}
    {Z : ι → κ → ℤ} {b : ℤ} (hs : ∀ i j, A i j = A j i)
    (hI : ∀ i j, j ≤ i → (I i j).Holds (A i j))
    (h : Passes Z (mirror fun i j => scaledBounds b (I i j))) : NegDef A :=
  negDef_of_lower hs (fun i j hij => scaledBounds_holds b (hI i j hij)) h

end Erdos1045.SecantMatrix
