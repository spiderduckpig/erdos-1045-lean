module

public import Diameter.Defs
public import Diameter.RegularGridFold

/-!
# Fixed-point enclosures for the spectral multipliers

All errors are in units of 10^(-24). The constant mode uses the limiting
value of the chord quotient.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.RegularGrid

open Spectral Perimeter Real

variable {n j h k : ℕ}

theorem coeff_spec (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126)
    (hj : j < n) (hk : k ∈ layers n) :
    |100 * (D : ℝ) * R n j k - (coeff n j k : ℝ)| ≤ 2 := by
  obtain ⟨hk₁,hk₂⟩ := mem_layers.mp hk
  have h₁ := raw_close he hl hu (show 1 ≤ n/2 by omega)
  have hk' := raw_close he hl hu hk₂
  have hkp := raw_pos he hl hu hk
  have hkl : 1/100 ≤ sine n k := sine_lower hl hu hk
  have hw := W_pos
  by_cases h : j = 0
  · rw [coeff, R, ite_eq_left h, ite_eq_left h]
    apply to_floor (by positivity)
    have hf : |(k : ℝ)| ≤ 126 := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (show k ≤ 126 by omega)
    have hi : Close 1 1 := by norm_num [Close]
    have hb := guarded_error h₁ hi hk' hi hkl (by norm_num) hf
    simp only [mul_one] at hb
    push_cast
    convert hb using 2
    congr 1
    field_simp
  rw [coeff, R, ite_eq_right h, ite_eq_right h]
  have hj₀ := Nat.pos_of_ne_zero h
  have hjp := fold_pos he hl hu hj₀ hj
  apply to_floor (by positivity)
  have hb := guarded_error (full_close he hl hu (k*j)) h₁ (fold_close he hl hu hj.le)
    hk' (fold_lower hl hu hj₀ hj) hkl (by norm_num : |(1:ℝ)| ≤ 126)
  simp only [one_mul] at hb
  push_cast
  convert hb using 2
  congr 1
  field_simp

theorem A_spec (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126)
    (hh : h ∈ layers n) (hk : k ∈ layers n) :
    |(D:ℝ) * layerA n h k - (A n h k : ℝ)| ≤ 1 := by
  have hh' := (mem_layers.mp hh).2
  have ha := abs_le.mp (coeff_spec he hl hu (show h+1 < n by omega) hk)
  have hb := abs_le.mp (coeff_spec he hl hu (show h-1 < n by omega) hk)
  rw [A]
  apply rounded (m := 100) _ (by decide)
  rw [abs_le, layerA]
  push_cast
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem B_spec (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126)
    (hh : h ∈ layers n) (hk : k ∈ layers n) :
    |(D:ℝ) * layerB n h k - (B n h k : ℝ)| ≤ 1 := by
  have hh' := (mem_layers.mp hh).2
  have ha := abs_le.mp (coeff_spec he hl hu (show h+1 < n by omega) hk)
  have hb := abs_le.mp (coeff_spec he hl hu (show h-1 < n by omega) hk)
  rw [B]
  apply rounded (m := 100) _ (by decide)
  rw [abs_le, layerB]
  push_cast
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem G_spec (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126)
    (hh : h ∈ layers n) :
    |(D:ℝ) * g n h - (G n h : ℝ)| ≤ 1 := by
  obtain ⟨hh₁,hh₂⟩ := mem_layers.mp hh
  by_cases hcond : 2 ≤ h ∧ h + 2 ≤ n
  · rw [G, g, ite_eq_left hcond, ite_eq_left hcond]
    have hn : 0 < n := by omega
    have hn' : 0 < (n : ℝ) := by positivity
    have hh' : 1 ≤ (h : ℝ) := by exact_mod_cast hh₁
    have hh'' : (h : ℝ) + 2 ≤ n := by exact_mod_cast hcond.2
    have hu' : (n : ℝ) ≤ 126 := by exact_mod_cast hu
    have hfp : 0 ≤ ((h : ℝ) - 1) * (n - (h : ℝ) - 1) := by
      exact mul_nonneg (by linarith) (by linarith)
    have hf : |((h : ℝ) - 1) * (n - (h : ℝ) - 1) / n| ≤ 126 := by
      rw [abs_of_nonneg (div_nonneg hfp hn'.le), div_le_iff₀ hn']
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have hp := fold_pos he hl hu (show 0 < h+1 by omega) (by omega)
    have hq := fold_pos he hl hu (show 0 < h-1 by omega) (by omega)
    have ha := raw_close he hl hu (show 1 ≤ n/2 by omega)
    have hb := guarded_error ha ha (fold_close he hl hu (by omega : h+1 ≤ n))
      (fold_close he hl hu (by omega : h-1 ≤ n)) (fold_lower hl hu (by omega) (by omega))
      (fold_lower hl hu (by omega) (by omega)) hf
    have hsp := sine_pos (show 0 < 1 by decide) (show 1 < n by omega)
    have hsu := sine_pos (show 0 < h+1 by omega) (show h+1 < n by omega)
    have hsv := sine_pos (show 0 < h-1 by omega) (show h-1 < n by omega)
    have hw := W_pos
    apply rounded (m := 50) _ (by decide)
    refine le_trans ?_ (show (2:ℝ) ≤ 4 by norm_num)
    apply to_floor (by positivity)
    push_cast [Nat.cast_sub (by omega : 1 ≤ n-h), Nat.cast_sub (by omega : h ≤ n),
      Nat.cast_sub (by omega : 1 ≤ h)]
    unfold u
    convert hb using 2
    congr 1 <;> field_simp <;> ring
  · simp [g,G,hcond]

end Erdos1045.RegularGrid
