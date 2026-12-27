module

public import Diameter.WordDirections
public import Diameter.BoxModel

/-!
# The projection of the two adjacent diameter constraints

No matching or optimality assumption is used here. The two projected
inequalities constrain the normal component of the center increment.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Word

open Real Secant Finset
open scoped ComplexConjugate Fin.NatCast

variable {m : ℕ} [NeZero m] {z : Fin (2 * m) → ℂ}

def midpointAxis (i : Fin (2 * m)) : ℂ := regular (2 * m) i * cis (step m)

def radiusLoss (z : Fin (2 * m) → ℂ) (i : Fin (2 * m)) : ℝ :=
  1 - (Cone.ratio z m i).re

def tangentCoord (z : Fin (2 * m) → ℂ) (i : Fin (2 * m)) : ℝ :=
  (Cone.ratio z m i).im

def normalCoord (z : Fin (2 * m) → ℂ) (i : Fin (2 * m)) : ℝ :=
  -(m : ℝ) * ((Cone.ratio z 1 i).im - (Cone.ratio z 1 (i + half m)).im)

def radialError (z : Fin (2 * m) → ℂ) (i : Fin (2 * m)) : ℝ :=
  (m : ℝ) * cos (step m) / sin (step m) * (radiusLoss z i + radiusLoss z (i + 1))

omit [NeZero m] in
theorem midpointAxis_norm (i : Fin (2 * m)) : ‖midpointAxis i‖ = 1 := by
  rw [midpointAxis, norm_mul, norm_regular, cis, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem midpointAxis_half (i : Fin (2 * m)) :
    midpointAxis (i + half m) = -midpointAxis i := by
  rw [midpointAxis, regular_add_half, neg_mul, midpointAxis]

theorem normalCoord_half (z : Fin (2 * m) → ℂ) (i : Fin (2 * m)) :
    normalCoord z (i + half m) = -normalCoord z i := by
  rw [normalCoord, normalCoord, add_half_twice]
  ring

theorem normalCoord_edge (z : Fin (2 * m) → ℂ) (i : Fin (2 * m)) :
    ((z (i + 1) - z i) * conj (midpointAxis i)).re =
      -(2 * sin (step m)) * (Cone.ratio z 1 i).im := by
  have h : z (i + 1) - z i = Cone.ratio z 1 i *
      (2 * (sin (step m) : ℂ) * Complex.I * midpointAxis i) := by
    have hn := Cone.regular_gap_ne (n := 2 * m) (k := 1)
      (Perimeter.mem_layers.mpr ⟨by decide, by have := NeZero.pos m; omega⟩) i
    rw [Cone.displacement, Nat.cast_one] at hn
    rw [Cone.ratio, Cone.chord, Cone.displacement, Cone.displacement, Nat.cast_one,
      midpointAxis, ← mul_assoc _ (regular (2 * m) i), ← (turn_diff (regular_step i)).1, div_mul_cancel₀ _ hn]
  have hu : midpointAxis i * conj (midpointAxis i) = 1 := by
    rw [Complex.mul_conj', midpointAxis_norm]; simp
  rw [h, mul_assoc, mul_assoc _ (midpointAxis i), hu, mul_one]
  simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_sin]
  ring

theorem normalCoord_projection (z : Fin (2 * m) → ℂ) (i : Fin (2 * m)) :
    ((center z (i + 1) - center z i) * conj (midpointAxis i)).re =
      epsilon m * normalCoord z i := by
  have he := normalCoord_edge z i
  have hf := normalCoord_edge z (i + half m)
  rw [midpointAxis_half, map_neg, mul_neg, Complex.neg_re] at hf
  have hd : center z (i + 1) - center z i =
      ((z (i + 1) - z i) + (z (i + half m + 1) - z (i + half m))) / 2 := by
    rw [center, center, show i + 1 + half m = i + half m + 1 by abel]
    ring
  rw [hd, div_mul_eq_mul_div, add_mul, Complex.div_ofNat_re, Complex.add_re, he,
    (neg_eq_iff_eq_neg.mp hf), normalCoord, epsilon]
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp
  ring

theorem diameter_projection (z : Fin (2 * m) → ℂ) (i : Fin (2 * m)) :
    ((diameter z i + diameter z (i + 1)) * conj (midpointAxis i)).re =
      cos (step m) * (2 - radiusLoss z i - radiusLoss z (i + 1)) -
        sin (step m) * (tangentCoord z (i + 1) - tangentCoord z i) := by
  have hu : midpointAxis i * conj (midpointAxis i) = 1 := by
    rw [Complex.mul_conj', midpointAxis_norm]; simp
  have h₁ : regular (2 * m) i = midpointAxis i * cis (-step m) := by
    rw [midpointAxis, cis_neg, mul_assoc, mul_inv_cancel₀ (cis_ne_zero _), mul_one]
  have h₂ : regular (2 * m) (i + 1) = midpointAxis i * cis (step m) := by
    rw [regular_step, midpointAxis, mul_assoc]
  have he : (diameter z i + diameter z (i + 1)) * conj (midpointAxis i) =
      Cone.ratio z m i * cis (-step m) + Cone.ratio z m (i + 1) * cis (step m) := by
    rw [diameter_from_ratio, diameter_from_ratio, h₁, h₂]
    calc
      _ = (Cone.ratio z m i * cis (-step m) + Cone.ratio z m (i + 1) * cis (step m)) *
          (midpointAxis i * conj (midpointAxis i)) := by ring
      _ = _ := by rw [hu, mul_one]
  rw [he]
  simp only [radiusLoss, tangentCoord, cis, Complex.add_re, Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg]
  ring

theorem projected_feasible (hf : Feasible z) (i : Fin (2 * m)) :
    ((diameter z i + diameter z (i + 1)) * conj (midpointAxis i)).re +
      epsilon m * |normalCoord z i| ≤ 2 := by
  have hp (j k : Fin (2 * m)) : ((z j - z k) * conj (midpointAxis i)).re ≤ 2 := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul, Complex.norm_conj, midpointAxis_norm, mul_one]
    exact hf _ _
  have he : diameter z i + diameter z (i + 1) + (center z (i + 1) - center z i) =
      z (i + 1) - z (i + half m) := by
    unfold center diameter
    ring
  have he' : diameter z i + diameter z (i + 1) - (center z (i + 1) - center z i) =
      z i - z (i + 1 + half m) := by
    unfold center diameter
    ring
  rw [← abs_of_pos (epsilon_pos m), ← abs_mul, ← normalCoord_projection]
  rcases le_total 0 (((center z (i + 1) - center z i) * conj (midpointAxis i)).re) with h | h
  · rw [abs_of_nonneg h, ← Complex.add_re, ← add_mul, he]
    exact hp _ _
  · rw [abs_of_nonpos h, ← sub_eq_add_neg, ← Complex.sub_re, ← sub_mul, he']
    exact hp _ _

theorem amplitude_eq (m : ℕ) [NeZero m] :
    epsilon m * Box.amplitude (2 * m) = 2 * (1 - cos (step m)) := by
  rw [Box.amplitude, Nat.cast_mul, Nat.cast_ofNat,
    show π / (2 * (2 * (m : ℝ))) = step m / 2 by unfold step; ring]
  exact Secant.amplitude m

theorem normalCoord_bound (hf : Feasible z) (i : Fin (2 * m)) :
    |normalCoord z i| ≤ Box.amplitude (2 * m) +
      (m : ℝ) * (tangentCoord z (i + 1) - tangentCoord z i) + radialError z i := by
  have he := projected_feasible hf i
  rw [diameter_projection] at he
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hs := (GridAngle.step_sin_pos m).ne'
  have hv : epsilon m * radialError z i =
      cos (step m) * (radiusLoss z i + radiusLoss z (i + 1)) := by
    rw [radialError, epsilon]
    field_simp
  have hu : epsilon m * m = sin (step m) := by rw [epsilon, div_mul_cancel₀ _ hm]
  apply le_of_mul_le_mul_left _ (epsilon_pos m)
  rw [mul_add, mul_add, amplitude_eq, ← mul_assoc (epsilon m), hu, hv]
  linarith only [he]

end Erdos1045.Word
