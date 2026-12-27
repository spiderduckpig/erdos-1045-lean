module

public import Diameter.WordLowRoots
public import Diameter.SecantRange46

/-!
# Combining the selected roots with the smooth chart classification
-/

@[expose] public section

namespace Erdos1045

theorem even_orbit_through46 {n : ℕ} (hn : 16 ≤ n)
    (hu : n ≤ 46 ∨ 128 ≤ n) (he : Even n) :
    ∃ z : Fin n → ℂ, LargeOrbit z :=
  Word.descriptions16_32.orbit_through Secant.through46 hn hu he

theorem even_unique_through46 {m : ℕ} [NeZero m] (hl : 8 ≤ m) (hu : m ≤ 23 ∨ 64 ≤ m) :
    ∃! z : Fin (2 * m) → ℂ, Word.Description z :=
  Word.descriptions16_32.unique_through Secant.through46 hl hu

theorem even_log_bounds_through46 {n : ℕ} (hl : 16 ≤ n) (hu : n ≤ 46) (he : Even n) :
    (GridTrial.target n : ℝ) < Real.log (M n / (n : ℝ)^n) ∧
    Real.log (M n / (n : ℝ)^n) < (GridTrial.target n : ℝ) + 1/10^20 :=
  Word.roots16_32.log_bounds_through Secant.through46 hl hu he

end Erdos1045
