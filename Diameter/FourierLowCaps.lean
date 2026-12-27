module

public import Diameter.ConeDualScalar
public import Diameter.FourierLow
public import Diameter.WordLowData
import Diameter.BuildAfterSecantRootPrices32

/-!
# Chord lengths for the low-order comparison

The entropy bound controls the shorter steps. At a half turn the
diameter gives the endpoint exactly, with no rounding in the sine.
-/

@[expose] public section

namespace Erdos1045.Word.Low

open Perimeter Spectral.Prices

private def budget (n : ℕ) : ℕ := if n = 12 then 1484 else 1362

private theorem double_grid {n : ℕ} (hn : n = 12 ∨ n = 14) : GridValid (2*n) where
  s_holds _ hj := Ticks.two_holds (RegularGrid.S_spec (even_two_mul n) (by omega) (by omega) hj)
  c_holds _ hj := Ticks.two_holds (RegularGrid.C_spec (even_two_mul n) (by omega) (by omega) hj)
  s_pos _ hj := RegularGrid.S_pos (even_two_mul n) (by omega) (by omega) hj

private theorem bounds {n : ℕ} (hn : n = 12 ∨ n = 14) :
    ∀ k : Fin 8, 1 ≤ k.val → k.val ≤ n/2 →
      (row n).U ≤ (budget n : ℚ)/10000 ∧
        (if k.val = n/2 then (1 : ℚ)
          else (Cone.Low.Rect.radial n k.val (budget n)).interval.hi) ≤ length n k.val := by
  rcases hn with rfl | rfl <;> decide +kernel

variable {m k : ℕ} [NeZero m] {z : Fin (2*m) → ℂ}

theorem length_cap (hn : 2*m = 12 ∨ 2*m = 14) (hz : Optimal z)
    (he : V z 1 1 ≤ ((row (2*m)).U : ℝ)) (hk : 1 ≤ k) (hk' : k ≤ m)
    (i : Fin (2*m)) : ‖Cone.ratio z k i‖ ≤ (length (2*m) k : ℝ) := by
  have hl : k ∈ layers (2*m) := mem_layers.mpr ⟨hk, by omega⟩
  obtain ⟨hu,hr⟩ := bounds hn ⟨k, by omega⟩ hk (by dsimp; omega)
  dsimp only at hr
  by_cases h : k = 2*m / 2
  · rw [ite_eq_left h] at hr
    have hd := Cone.Dual.capRadius_bound hz.1 hz.injective (priorU := 0) (by simp) hl i
    have ha : Perimeter.angle (2*m) k = Real.pi/2 := by
      rw [show k = m by omega, Perimeter.angle]
      have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
      push_cast
      field_simp
    simp [Cone.Dual.capRadius, ha] at hd
    exact hd.trans (by simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hr)
  rw [ite_eq_right h] at hr
  have hu' : V z 1 1 ≤ (budget (2*m) : ℝ)/10000 :=
    he.trans (by simpa using (Rat.cast_le (K := ℝ)).mpr hu)
  have hc := Cone.Dual.capRadius_bound hz.1 hz.injective (priorU := budget (2*m))
    (fun _ => hu') hl i
  exact hc.trans ((Cone.Low.Rect.radial_holds (double_grid hn) hl _).2.trans (Rat.cast_le.mpr hr))

end Erdos1045.Word.Low
