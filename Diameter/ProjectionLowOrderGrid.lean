module

public import Diameter.RegularGridFold
import Diameter.BuildAfterRegularGridSpectral

/-!
# Enclosing spectral layer factors using every second point of a finer circle

The numerator index in a chord quotient is a product. Doubling this index
once, after multiplication, gives the same sine on the finer grid. The
zeroth frequency uses the limiting quotient.
-/

@[expose] public section

namespace Erdos1045.Cone.Low.Harmonic

open Spectral RegularGrid Perimeter

def atS (n j : ℕ) := foldS (2*n) (2*j)

def chord (n j k : ℕ) : ℤ :=
  if j = 0 then (100 * (D : ℤ) * k * atS n 1) / atS n k
  else (100 * (D : ℤ) * fullS (2*n) (2*(k*j)) * atS n 1) /
    (atS n j * (atS n k : ℤ))

def aTick (n h k : ℕ) : ℤ := (chord n (h+1) k + chord n (h-1) k + 100) / 200

def bTick (n h k : ℕ) : ℤ := (chord n (h+1) k - chord n (h-1) k + 100) / 200

noncomputable section

variable {n j h k : ℕ}

theorem double_sine (n j : ℕ) : sine (2*n) (2*j) = sine n j := by
  simp only [sine, Nat.cast_mul, Nat.cast_ofNat]
  rw [← mul_assoc, mul_comm Real.pi (2 : ℝ), mul_assoc,
    mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem near_sine (hl : 8 ≤ n) (hu : n ≤ 63) (hj : j ≤ n) :
    Close (sine n j) ((atS n j : ℝ)/W) := by
  rw [← double_sine n]
  exact fold_close (even_two_mul n) (by omega) (by omega) (by omega : 2*j ≤ 2*n)

theorem pos_sine (hl : 8 ≤ n) (hu : n ≤ 63) (hj : 0 < j) (hj' : j < n) :
    0 < atS n j ∧ 1/100 ≤ sine n j := by
  rw [← double_sine n]
  exact ⟨fold_pos (even_two_mul n) (by omega) (by omega) (by omega : 0 < 2*j) (by omega),
    fold_lower (by omega) (by omega) (by omega) (by omega)⟩

theorem chord_spec (hl : 8 ≤ n) (hu : n ≤ 63) (hj : j < n) (hk : k ∈ layers n) :
    |100 * (D : ℝ) * R n j k - (chord n j k : ℝ)| ≤ 2 := by
  obtain ⟨hk₁,hk₂⟩ := mem_layers.mp hk
  have h₁ := near_sine hl hu (show 1 ≤ n by omega)
  have hk' := near_sine hl hu (show k ≤ n by omega)
  obtain ⟨hkp,hkl⟩ := pos_sine hl hu hk₁ (by omega)
  have hw := W_pos
  by_cases h : j = 0
  · rw [chord, R, ite_eq_left h, ite_eq_left h]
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
  rw [chord, R, ite_eq_right h, ite_eq_right h]
  obtain ⟨hjp,hjl⟩ := pos_sine hl hu (Nat.pos_of_ne_zero h) hj
  apply to_floor (by positivity)
  have hg := full_close (even_two_mul n) (by omega) (by omega) (2*(k*j))
  rw [double_sine n] at hg
  have hb := guarded_error hg h₁ (near_sine hl hu hj.le) hk' hjl hkl
    (by norm_num : |(1:ℝ)| ≤ 126)
  simp only [one_mul] at hb
  push_cast
  convert hb using 2
  congr 1
  field_simp

theorem layer_spec (hl : 8 ≤ n) (hu : n ≤ 63) (hh : h ∈ layers n) (hk : k ∈ layers n) :
    |(D:ℝ) * layerA n h k - (aTick n h k : ℝ)| ≤ 1 ∧
    |(D:ℝ) * layerB n h k - (bTick n h k : ℝ)| ≤ 1 := by
  have hh' := (mem_layers.mp hh).2
  have ha := abs_le.mp (chord_spec hl hu (show h+1 < n by omega) hk)
  have hb := abs_le.mp (chord_spec hl hu (show h-1 < n by omega) hk)
  rw [aTick,bTick]
  constructor
  · apply rounded (m := 100) _ (by decide)
    rw [abs_le, layerA]
    push_cast
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  · apply rounded (m := 100) _ (by decide)
    rw [abs_le, layerB]
    push_cast
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

end

end Erdos1045.Cone.Low.Harmonic
