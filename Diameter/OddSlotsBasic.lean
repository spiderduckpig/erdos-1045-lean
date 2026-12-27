module

public import Diameter.Defs
public import Diameter.PerimeterSlotDefs

/-!
# Two polynomial moments of one slot

The substitution u = j/k turns the discrete kernel into differences
of F and G. A one-sided estimate with factor 1.013 holds from k = 13.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.OddCase

open Perimeter.Uniform

theorem slot_moments {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    0 ≤ G a - G b ∧ 0 ≤ F a - F b ∧ F a - F b ≤ b * (G a - G b) := by
  have hx : 0 ≤ 1 - a := sub_nonneg.mpr (hab.trans hb)
  have hy : 0 ≤ 1 - b := sub_nonneg.mpr hb
  have hxy : 1 - b ≤ 1 - a := sub_le_sub_left hab _
  have hg : 0 ≤ G a - G b := by
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ hy hxy 3) (by norm_num))
  refine ⟨hg, ?_, ?_⟩
  · have he : F a - F b = a * (G a - G b) +
        (b-a)^2 * ((1-a)^2 + 2*(1-a)*(1-b) + 3*(1-b)^2) / 12 := by
      unfold F G
      ring
    rw [he]
    exact add_nonneg (mul_nonneg ha hg) (by positivity)
  · have he : b * (G a - G b) - (F a - F b) =
        (b-a)^2 * (3*(1-a)^2 + 2*(1-a)*(1-b) + (1-b)^2) / 12 := by
      unfold F G
      ring
    exact sub_nonneg.mp (he.symm ▸ (by positivity :
      0 ≤ (b-a)^2 * (3*(1-a)^2 + 2*(1-a)*(1-b) + (1-b)^2) / 12))

private def A (j k : ℝ) :=
  k^3 * (k-j)^2 + (k^3 - 10*(k-j)*k^2 + 3*k*(k-j)^2) / 12 + k/16 + j/24

private theorem slot_expand (j k : ℝ) (hk : 13 ≤ k) :
    F (j / (k+1/2)) - F (j / (k-1/2)) =
      j^2 * A j k / ((k-1/2)*(k+1/2))^4 := by
  have hp : 0 < k-1/2 := by linarith
  have hq : 0 < k+1/2 := by linarith
  generalize he₁ : k-1/2 = p at hp ⊢
  generalize he₂ : k+1/2 = q at hq ⊢
  unfold A F
  field_simp
  rw [← he₁, ← he₂]
  ring

private theorem slot_numer {j k : ℝ} (hj : 0 ≤ j) (hk : 0 ≤ k) :
    k * (k-j)^2 * (k^2-2) ≤ A j k := by
  have he : A j k - k * (k-j)^2 * (k^2-2) =
      k * ((k - 5*(k-j))^2 + 2*(k-j)^2) / 12 + k/16 + j/24 := by
    unfold A
    ring
  rw [← sub_nonneg, he]
  positivity

private theorem slot_denom {k : ℝ} (hk : 13 ≤ k) :
    ((k-1/2)*(k+1/2))^4 ≤ 1.013 * k^4 * (k^2-1) * (k^2-2) := by
  have hk' : 169 ≤ k^2 := by nlinarith
  have hp : 0 ≤ 0.013 * k^2 - 2.039 := by linarith
  linarith only [mul_nonneg hp (by positivity : 0 ≤ k^6), sq_nonneg (k^2), hk']

theorem slot_mass_le {j k : ℕ} (hk : 13 ≤ k) :
    mass j k ≤ 1.013 *
      (F ((j : ℝ) / (k+1/2)) - F ((j : ℝ) / (k-1/2))) := by
  have hkr : (13 : ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : 0 < (k : ℝ) - 1/2 := by linarith
  have h₂ : 0 < (k : ℝ)^2 - 1 := by nlinarith
  rw [mass, slot_expand _ _ hkr, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left (slot_denom hkr)
    (by positivity : 0 ≤ (j : ℝ)^2 * ((k : ℝ)-j)^2)).trans ?_
  have ha := slot_numer (Nat.cast_nonneg (α := ℝ) j) (Nat.cast_nonneg (α := ℝ) k)
  have hb := mul_le_mul_of_nonneg_left ha
    (by positivity : 0 ≤ 1.013 * (j : ℝ)^2 * ((k : ℝ)^3 * ((k : ℝ)^2-1)))
  linarith only [hb]

end Erdos1045.OddCase
