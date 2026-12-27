module

public import Diameter.Defs
public import Diameter.IntervalPriceCalc
public import Diameter.IntervalScoresSmall
import Diameter.BuildGroup0372

@[expose] public section

namespace Erdos1045.Cone.Plain

open Filters Filters.Grid GridModel

theorem score_cap_grid {m scale : ℕ} [NeZero m] {t : Tables} (hs : 0 < scale)
    (ht : tablesCheck (2*m) scale t = true)
    (h : (GridModel.upper m (balancedCode m) t : ℚ) ≤
      (unit : ℚ)^2 * scale * (4 * (((2*m : ℕ) : ℚ)^2 * scoreCap (2*m)))) :
    Box.score (Word.canonical m) ≤ (scoreCap (2*m) : ℝ) := by
  have h₁ := (Rat.cast_le (K := ℝ)).mpr h
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] at h₁
  have h₂ := (GridModel.upper_sound ht (balancedCode m)).trans h₁
  rw [word_balancedCode] at h₂
  have hp : 0 < (unit : ℝ)^2 * scale := by unfold unit; positivity
  have hn := NeZero.pos m
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < ((2*m : ℕ) : ℝ)^2)).mp
    ((mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 4)).mp ((mul_le_mul_iff_right₀ hp).mp h₂))

set_option maxRecDepth 10000 in
theorem score16 : Box.score (Word.canonical 8) ≤ (scoreCap 16 : ℝ) :=
  score_cap_grid (by decide) gridCheck8 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem score22 : Box.score (Word.canonical 11) ≤ (scoreCap 22 : ℝ) :=
  score_cap_grid (by decide) gridCheck11 (by decide +kernel)

theorem prices16 {j : ℕ} (hj : j < stages 16) (b : Bool) :
    let w := (input 16 j b).real
    0 ≤ w.d 16 ((prev 16 j false : ℝ)/10000) (constants1 16) b ∧
    0 ≤ w.zeta 16 ∧
      w.total 16 ((mu0 16 : ℝ)/1000000) (Box.score (Word.canonical 8)) ≤
        (target 16 j b : ℝ)/10000 :=
  prices_of_le (n := 16) (by decide) (by decide) (by decide) hj b score16

end Erdos1045.Cone.Plain
