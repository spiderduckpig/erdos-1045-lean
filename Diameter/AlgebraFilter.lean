module

public import Diameter.FiltersGeo
public import Diameter.FrozenActual
public import Diameter.WordProjection
public import Diameter.TailCenter
import Diameter.BuildAfterTailCurve

/-!
# Crossing projections for the spectral filter

The orientations in the midpoint frame give the sine and radial
identities exactly. Antiperiodicity of the sign and both coordinates
of the center increment extends the identities to every slot.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

open Real Secant
open Word (half matchDirection)
open scoped ComplexConjugate

variable {m : ℕ} [NeZero m] {s : Fin (2*m) → Bool} {z : Fin (2*m) → ℂ}
  {τ δ : ℝ}

private theorem filter_eps (m : ℕ) : Frozen.eps (2*m) = epsilon m := by
  rw [Frozen.eps, GridAngle.angle_eq, epsilon, Nat.cast_mul, Nat.cast_ofNat,
    mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

private theorem filter_mid (i : Fin m) : mid i = Frozen.axis (slot i) := by
  rw [mid, grid_eq_regular, Frozen.axis, Spectral.phase, Nat.cast_one, mul_one, Word.cis]

private theorem filter_increment (z : Fin (2*m) → ℂ) (i : Fin m) :
    increment mid (epsilon m) z i =
      ((Tail.radial (Tail.grid (center z)) (slot i) : ℂ) +
       (Tail.transverse (Tail.grid (center z)) (slot i) : ℂ) * Complex.I) := by
  have h := Frozen.center_increment (Tail.grid (center z)) (slot i)
  rw [Frozen.grid_apply, Frozen.grid_apply, ← filter_mid, filter_eps] at h
  have hu : mid i * conj (mid i) = 1 := by
    rw [Complex.mul_conj', norm_mid]
    simp
  rw [increment, h, div_eq_iff (Complex.ofReal_ne_zero.mpr (epsilon_pos m).ne')]
  rw [mul_right_comm _ _ (conj (mid i)), mul_right_comm (mid i) _ (conj (mid i)),
    hu, one_mul, mul_comm]

private theorem filter_coordinates (z : Fin (2*m) → ℂ) (i : Fin m) :
    normal mid (epsilon m) z i = Tail.radial (Tail.grid (center z)) (slot i) ∧
    transverse mid (epsilon m) z i = Tail.transverse (Tail.grid (center z)) (slot i) := by
  simp [normal, transverse, filter_increment]

private theorem filter_match (z : Fin (2*m) → ℂ) (i : Fin m) :
    matchDirection z (slot i) = matchAngle grid z i := by
  rw [matchDirection, Word.half_ratio, matchAngle, matched, grid_eq_regular]

private theorem filter_match_next (z : Fin (2*m) → ℂ) (i : Fin m) :
    matchDirection z (slot i + 1) = matchAngle grid z (i+1) := by
  rcases slot_next i with h | h
  · rw [h, filter_match]
  · rw [h, Word.matchDirection_half, filter_match]

private theorem filter_amplitude (s : Fin (2*m) → Bool) (i : Fin (2*m)) :
    epsilon m * (polarity s i * Box.field s i) = 2 * (1 - cos (step m)) := by
  have he : polarity s i * Box.field s i = Box.amplitude (2*m) := by
    cases h : s i <;> simp [polarity, Box.field, h]
  rw [he, Word.amplitude_eq]

private def AtCrossing (s : Fin (2*m) → Bool) (z : Fin (2*m) → ℂ)
    (δ : ℝ) (i : Fin (2*m)) : Prop :=
  let θ := matchDirection z
  let Y := Tail.grid (center z)
  ∃ χ : ℝ, |θ i - χ| ≤ δ ∧ |θ (i+1) - χ| ≤ δ ∧
    2*sin χ = cos (π/((2*m : ℕ) : ℝ))*(sin (θ i)+sin (θ (i+1))) +
      Frozen.eps (2*m) * vertical s θ Y i ∧
    Frozen.eps (2*m) * (polarity s i * (Tail.radial Y i - Box.field s i) -
      Tail.omegaField (fun j => sin (θ j)) i) =
      residual (θ i) (θ (i+1)) χ (cos (π/((2*m : ℕ) : ℝ)))

private theorem filter_slot (hc : Word.Contacts s z)
    (hr : Rotations s grid mid z τ δ) (i : Fin m) : AtCrossing s z δ (slot i) := by
  have hd := (grid_frame m).directions (contacts_of_word hc)
  have hr₁ := hr.diff (grid_frame m) (contacts_of_word hc) i i (hr.left i)
  have hr₂ := hr.diff (grid_frame m) (contacts_of_word hc) i (i+1) (hr.right i)
  have hi := (grid_frame m).cross_im s z i
  have he := (grid_frame m).cross_re s z i
  simp only [radial, tangent, hd.cross_im, hd.cross_re, hd.match_im, hd.match_re,
    Pi.zero_apply, mul_zero, zero_div, add_zero, (filter_coordinates z i).1,
    (filter_coordinates z i).2, cosine] at hi he
  have hs : Secant.sign s i = polarity s (slot i) := rfl
  rw [hs] at hi he
  have hn : (((2*m : ℕ) : ℝ) / 2) = 2 * (m:ℝ) / 2 := by norm_num
  simp only [AtCrossing]
  refine ⟨crossAngle s mid z i, ?_, ?_, ?_, ?_⟩
  · rw [filter_match]
    exact hr₁
  · rw [filter_match_next]
    exact hr₂
  · simp only [vertical, Tail.omegaField, filter_match_next, filter_match, matchAngle,
      crossAngle, filter_eps, GridAngle.angle_eq, hn]
    linarith only [hi]
  · simp only [residual, Tail.omegaField, filter_match_next, filter_match, matchAngle,
      crossAngle, filter_eps, GridAngle.angle_eq, hn]
    linarith only [he, filter_amplitude s (slot i)]

private theorem filter_half (hs : Word.Anti s) {i : Fin (2*m)}
    (hi : AtCrossing s z δ i) : AtCrossing s z δ (i + half m) := by
  have hσ : polarity s (i + half m) = -polarity s i := by
    cases h : s i <;> simp [polarity, hs i, h]
  have hf : Box.field s (i + half m) = -Box.field s i := by
    cases h : s i <;> simp [Box.field, hs i, h]
  have hy : Tail.transverse (Tail.grid (center z)) (i + half m) =
      -Tail.transverse (Tail.grid (center z)) i := by
    rw [Tail.transverse, Tail.transverse, map_add, Frozen.half_equiv,
      Tail.edgeReal_shift rfl (Frozen.center_period z)]
  have hx := Tail.radial_anti (Frozen.center_period z) i
  have hr : -Tail.radial (Tail.grid (center z)) i - -Box.field s i =
      -(Tail.radial (Tail.grid (center z)) i - Box.field s i) := by ring
  simpa only [AtCrossing, vertical, Tail.omegaField, add_right_comm i (half m) 1,
    Word.matchDirection_half, hσ, hf, hx, hy, hr, neg_mul_neg] using hi

/-- Both crossing identities hold at all orders, with no hypothesis on
the endpoint angles beyond the principal-argument rotation tests. -/
theorem crossing_of_rotations (hs : Word.Anti s) (hc : Word.Contacts s z)
    (hr : Rotations s grid mid z τ δ) :
    CrossingData s (matchDirection z) (Tail.grid (center z)) τ δ := by
  constructor
  · intro i
    rw [matchDirection, Word.half_ratio]
    exact Word.rotated_bound hr hc i
  · intro i
    change AtCrossing s z δ i
    have h (j : Fin (2*m)) (hj : j.val < m) : AtCrossing s z δ j :=
      filter_slot hc hr ⟨j.val, hj⟩
    by_cases hi : i.val < m
    · exact h i hi
    · have hh := filter_half hs (h (i + half m) (by
        rw [Word.val_add_half, ite_eq_right hi]
        omega))
      rw [Word.add_half_twice] at hh
      exact hh

theorem actual_crossing (_hm : 12 ≤ m) (hs : Word.Anti s) (hc : Word.Contacts s z)
    (hr : Rotations s grid mid z τ δ) :
    CrossingData s (matchDirection z) (Tail.grid (center z)) τ δ :=
  crossing_of_rotations hs hc hr

end Erdos1045.Filters
