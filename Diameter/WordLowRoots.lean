module

public import Diameter.WordComplete
public import Diameter.WordAssembly
public import Diameter.StationarySelected16
public import Diameter.StationarySelected18
public import Diameter.StationarySelected20
public import Diameter.StationarySelected22
public import Diameter.StationarySelected24
public import Diameter.StationarySelected26
public import Diameter.StationarySelected28
public import Diameter.StationarySelected30
public import Diameter.StationarySelected32

/-!
# Isolated roots and product values at orders sixteen to thirty-two
-/

@[expose] public section

namespace Erdos1045

theorem Word.roots16_32 : Word.Roots16_32 where
  n16 := ⟨Stationary.Order16.reference, Secant.Order16.result⟩
  n18 := ⟨Stationary.Order18.reference, Secant.Order18.result⟩
  n20 := ⟨Stationary.Order20.reference, Secant.Order20.result⟩
  n22 := ⟨Stationary.Order22.reference, Secant.Order22.result⟩
  n24 := ⟨Stationary.Order24.reference, Secant.Order24.result⟩
  n26 := ⟨Stationary.Order26.reference, Secant.Order26.result⟩
  n28 := ⟨Stationary.Order28.reference, Secant.Order28.result⟩
  n30 := ⟨Stationary.Order30.reference, Secant.Order30.result⟩
  n32 := ⟨Stationary.Order32.reference, Secant.Order32.result⟩

theorem even_log_bounds16_32 {n : ℕ} (hl : 16 ≤ n) (hu : n ≤ 32) (he : Even n) :
    (GridTrial.target n : ℝ) < Real.log (M n / (n : ℝ)^n) ∧
    Real.log (M n / (n : ℝ)^n) < (GridTrial.target n : ℝ) + 1/10^20 :=
  Word.roots16_32.log_bounds_through Secant.Through.start hl hu he

end Erdos1045
