module

public import Diameter.WordEdgePhase
public import Diameter.WordCone
public import Diameter.IntervalRotations
public import Diameter.IntervalEndpoints
public import Diameter.ConeField
import Diameter.BuildAfterFrozenTurn

/-!
# Angular localization of boundary edges and matching diameters
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Word

open Real Secant GridAngle
open scoped ComplexConjugate Fin.NatCast

variable {m : ℕ} [NeZero m] {s : Fin (2 * m) → Bool} {z : Fin (2 * m) → ℂ}

theorem regular_step (i : Fin (2 * m)) :
    regular (2 * m) (i + 1) = regular (2 * m) i * (cis (step m) * cis (step m)) := by
  rw [← grid_eq_regular, grid_add, grid_one, Spectral.phase, Nat.cast_one, mul_one,
    angle_eq, cis]

theorem half_ratio (z : Fin (2 * m) → ℂ) (i : Fin (2 * m)) :
    Cone.ratio z m i = diameter z i * conj (regular (2 * m) i) := by
  have he : (m : Fin (2 * m)) = half m :=
    Fin.ext (Fin.val_cast_of_lt (by have := NeZero.pos m; omega))
  have hn := Cone.regular_gap_ne (n := 2 * m) (k := m)
    (Perimeter.mem_layers.mpr ⟨NeZero.pos m, by omega⟩) i
  rw [Cone.ratio, Cone.chord, div_eq_iff hn, Cone.displacement, Cone.displacement, he,
    regular_add_half, diameter]
  have hu : regular (2 * m) i * conj (regular (2 * m) i) = 1 := by
    rw [Complex.mul_conj', norm_regular]; simp
  linear_combination (z i - z (i + half m)) * hu

theorem rotated_bound {τ δ : ℝ} (hr : Rotations s grid mid z τ δ)
    (hc : Contacts s z) (i : Fin (2 * m)) :
    |(diameter z i * conj (regular (2 * m) i)).arg| ≤ τ := by
  rw [← grid_eq_regular]
  have hlo (j : Fin (2 * m)) (hj : j.val < m) :
      |(diameter z j * conj (grid j)).arg| ≤ τ :=
    hr.bound (grid_frame m) (contacts_of_word hc) ⟨j.val, hj⟩
  by_cases hi : i.val < m
  · exact hlo i hi
  have h := hlo (i + half m) (by rw [val_add_half, ite_eq_right hi]; omega)
  rw [diameter, add_half_twice, grid_opposite, map_neg, ← neg_sub (z i), neg_div, neg_mul_neg] at h
  exact h

theorem half_angle (hl : 8 ≤ m) (hu : m ≤ 63)
    (ho : BoundaryOrder z) (hz : Optimal z) (hc : Contacts s z)
    (hd : Cone.alignment z (regular (2 * m)) ≤ ((table (2 * m)).D : ℝ))
    (he : Perimeter.V z 1 1 ≤ ((table (2 * m)).U : ℝ)) (i : Fin (2 * m)) :
    |(Cone.ratio z m i).arg| ≤ (angleCap (2 * m) m : ℝ) := by
  have ha := diameter_cap (even_two_mul m) (by omega) (by omega)
  rw [show 2 * m / 2 = m by omega] at ha
  rw [half_ratio]
  exact (rotated_bound (rotations hl hu ho hz.injective hc hd he) hc i).trans ha

theorem edge_angle (hl : 8 ≤ m) (hu : m ≤ 63)
    (ho : BoundaryOrder z) (hz : Optimal z) (hc : Contacts s z)
    (hd : Cone.alignment z (regular (2 * m)) ≤ ((table (2 * m)).D : ℝ))
    (he : Perimeter.V z 1 1 ≤ ((table (2 * m)).U : ℝ)) (i : Fin (2 * m)) :
    |(Cone.ratio z 1 i).arg| ≤ (angleCap (2 * m) 1 : ℝ) := by
  have hr := rotations hl hu ho hz.injective hc hd he
  have hm := rotated_bound hr hc
  obtain ⟨hp, hv⟩ := edges_of_entropy hz.injective he i
  have ha := edge_cap (even_two_mul m) (by omega) (by omega) hp hv
  rw [angle_eq] at ha
  let r := sin (step m) * edgeRatio z i / 2
  have hrp : 0 < r := by unfold r; exact div_pos (mul_pos (step_sin_pos m) hp) zero_lt_two
  have heq : ‖z (i + 1) - z i‖ / 2 / 2 = r := by
    have hn := (step_sin_pos m).ne'
    unfold r edgeRatio
    field_simp
  have hD (j : Fin (2 * m)) : ‖diameter z j‖ = 1 := by
    rw [diameter, norm_div, hc.opposite]; norm_num
  have hE : ‖transverseAxis s z i‖ = 1 := by
    dsimp only [transverseAxis]
    rw [norm_div, hc.crossing]; norm_num
  obtain ⟨hL,hR⟩ := turns (by omega : 1 < m) ho s i
  have hw := turn_diff (regular_step i)
  rw [Cone.ratio, Cone.chord, Cone.displacement, Cone.displacement, Nat.cast_one]
  cases hs : s i
  · have h : diameter z (i + 1) - transverseAxis s z i = (z (i + 1) - z i) / 2 := by
      simp only [diameter, transverseAxis, crossing, hs, Bool.false_eq_true, ite_false,
        show i + 1 + half m = i + half m + 1 by abel, ← sub_div, sub_sub_sub_cancel_right]
    have hh := (turn_of_chord hE (hD (i + 1)) hR.1 r
      (by rw [h, norm_div]; norm_num; exact heq)).2
    have he' : z (i + 1) - z i =
        2 * ((2 * r : ℝ) : ℂ) * Complex.I * diameter z (i + 1) * cis (-arcsin r) := by
      rw [h] at hh
      push_cast
      linear_combination 2 * hh
    rw [he', hw.2]
    refine (arg_of_turns (hD _) (norm_regular _) (mul_pos zero_lt_two hrp) (step_sin_pos m)).trans ?_
    rw [neg_sub_neg, abs_sub_comm]
    exact (add_le_add le_rfl (hm _)).trans ha
  · have h : transverseAxis s z i - diameter z i = (z (i + 1) - z i) / 2 := by
      simp only [diameter, transverseAxis, crossing, hs, ite_true, ← sub_div,
        sub_sub_sub_cancel_right]
    have hh := (turn_of_chord (hD i) hE hL.1 r
      (by rw [h, norm_div]; norm_num; exact heq)).1
    have he' : z (i + 1) - z i =
        2 * ((2 * r : ℝ) : ℂ) * Complex.I * diameter z i * cis (arcsin r) := by
      rw [h] at hh
      push_cast
      linear_combination 2 * hh
    rw [he', hw.1]
    exact (arg_of_turns (hD _) (norm_regular _) (mul_pos zero_lt_two hrp) (step_sin_pos m)).trans
      ((add_le_add le_rfl (hm _)).trans ha)

end Erdos1045.Word
