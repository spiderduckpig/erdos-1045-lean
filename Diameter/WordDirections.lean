module

public import Diameter.WordAngles

/-!
# Matched directions and their angular averages
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Word

open Real Secant Finset
open scoped ComplexConjugate

variable {m : ℕ} [NeZero m] {s : Fin (2 * m) → Bool} {z : Fin (2 * m) → ℂ}

/-- Principal angular displacement of an oriented opposite chord. -/
def matchDirection (z : Fin (2 * m) → ℂ) (i : Fin (2 * m)) : ℝ :=
  (Cone.ratio z m i).arg

theorem half_ratio_period (z : Fin (2 * m) → ℂ) (i : Fin (2 * m)) :
    Cone.ratio z m (i + half m) = Cone.ratio z m i := by
  rw [half_ratio, half_ratio, diameter_half, regular_add_half, map_neg, neg_mul_neg]

theorem matchDirection_half (z : Fin (2 * m) → ℂ) (i : Fin (2 * m)) :
    matchDirection z (i + half m) = matchDirection z i := by
  rw [matchDirection, matchDirection, half_ratio_period]

theorem abs_matchDirection (z : Fin (2 * m) → ℂ) (i : Fin (2 * m)) :
    |matchDirection z i| ≤ π := Complex.abs_arg_le_pi _

theorem diameter_from_ratio (z : Fin (2 * m) → ℂ) (i : Fin (2 * m)) :
    diameter z i = regular (2 * m) i * Cone.ratio z m i := by
  rw [half_ratio, mul_left_comm, Complex.mul_conj', norm_regular]
  simp

theorem center_add_diameter (z : Fin (2 * m) → ℂ) (i : Fin (2 * m)) :
    center z i + diameter z i = z i := by
  unfold center diameter
  ring

theorem norm_half_ratio (z : Fin (2 * m) → ℂ) (i : Fin (2 * m)) :
    ‖Cone.ratio z m i‖ = ‖z i - z (i + half m)‖ / 2 := by
  rw [half_ratio, norm_mul, Complex.norm_conj, norm_regular, mul_one, diameter, norm_div]
  norm_num

theorem Contacts.norm_ratio (hc : Contacts s z) (i : Fin (2 * m)) :
    ‖Cone.ratio z m i‖ = 1 := by
  rw [norm_half_ratio, hc.opposite]
  norm_num

theorem Contacts.diameter_eq (hc : Contacts s z) (i : Fin (2 * m)) :
    diameter z i = regular (2 * m) i * cis (matchDirection z i) := by
  rw [diameter_from_ratio, matchDirection, cis_arg (hc.norm_ratio i)]

theorem Contacts.ratio_cos (hc : Contacts s z) (i : Fin (2 * m)) :
    (Cone.ratio z m i).re = cos (matchDirection z i) := by
  simpa only [matchDirection, hc.norm_ratio i, one_mul] using
    (Complex.norm_mul_cos_arg (Cone.ratio z m i)).symm

theorem Contacts.ratio_sin (hc : Contacts s z) (i : Fin (2 * m)) :
    (Cone.ratio z m i).im = sin (matchDirection z i) := by
  simpa only [matchDirection, hc.norm_ratio i, one_mul] using
    (Complex.norm_mul_sin_arg (Cone.ratio z m i)).symm

theorem half_mem_layers (m : ℕ) [NeZero m] : m ∈ Perimeter.layers (2 * m) :=
  Perimeter.mem_layers.mpr ⟨NeZero.pos m, by omega⟩

theorem Contacts.sin_sum (hc : Contacts s z) (hg : Gauge z) :
    ∑ i, sin (matchDirection z i) = 0 := by
  simp_rw [← hc.ratio_sin, ← Complex.im_sum, Cone.mean_ratio z (half_mem_layers m), hg.2.1]

theorem deficit_sum (z : Fin (2 * m) → ℂ) :
    Cone.deficit z = ((2 * m : ℕ) : ℝ) * ∑ i, (1 - (Cone.ratio z m i).re) := by
  rw [Cone.deficit_eq, sum_sub_distrib, ← Complex.re_sum, Cone.mean_ratio z (half_mem_layers m),
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem Contacts.deficit_eq (hc : Contacts s z) :
    Cone.deficit z = ((2 * m : ℕ) : ℝ) * ∑ i, (1 - cos (matchDirection z i)) := by
  simp_rw [deficit_sum, hc.ratio_cos]

end Erdos1045.Word
