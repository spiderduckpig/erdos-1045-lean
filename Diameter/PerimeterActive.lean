module

public import Diameter.PerimeterCell
public import Diameter.AlgebraActive
import Diameter.BuildAfterEvenGreen

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green.Support

open Real Set

variable {u d t x : ℝ}

def allowance (u : ℝ) : ℝ := if u = 0 then 412 else 122

theorem allowance_lower (u : ℝ) : 9 ≤ allowance u := by
  unfold allowance
  split <;> norm_num

private theorem active_lower (hu : u = 0 ∨ u = 1) (hd' : d ≤ π/64)
    (ht : 0 < t) (hs : P t = W u t)
    (hx : t - d/2 ≤ x) (hx' : x ≤ π/2) : -allowance u ≤ P'' x := by
  rcases hu with rfl | rfl
  · have ht₀ : 0.075 < t := by
      by_contra! hh
      have he : 0 ≤ W 0 t := (abs_nonneg _).trans (le_max_left _ _)
      linarith only [he, hs, inactive_zero ht hh]
    have hx₀ : 0.0504 ≤ x := by linarith only [pi_lt_d4, ht₀, hx, hd']
    have hd : 0.05 ≤ sin x := by
      refine le_trans ?_ (Perimeter.sin_mono (by norm_num) hx' hx₀)
      linarith only [sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 0.0504)]
    refine le_trans ?_ (P''_lower (by linarith) hx' (by norm_num) hd)
    norm_num [allowance]
  · have ht₀ : 0.12 < t := by
      by_contra! hh
      have he : 1 * |sin (3*t)| ≤ W 1 t := le_max_right _ _
      linarith only [he, hs, inactive_one ht hh]
    have hx₀ : 0.0954 ≤ x := by linarith only [pi_lt_d4, ht₀, hx, hd']
    have hd : 0.0952 ≤ sin x := by
      refine le_trans ?_ (Perimeter.sin_mono (by norm_num) hx' hx₀)
      linarith only [sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 0.0954)]
    refine le_trans ?_ (P''_lower (by linarith) hx' (by norm_num) hd)
    norm_num [allowance]

/-- A branch selected at the center controls the whole interval from below. -/
theorem midpoint_full (hu : u = 0 ∨ u = 1) (hd : 0 < d) (hd' : d ≤ π/64)
    (ht : d ≤ t) (ht' : t + d/2 ≤ π/2) :
    d * W u t ≤ (∫ x in (t-d/2)..(t+d/2), W u x) + allowance u * d^3/24 := by
  have hc := allowance_lower u
  rcases le_total (u * |sin (3*t)|) |P t| with hp | hp
  · have he : W u t = |P t| := max_eq_left hp
    rcases le_total 0 (P t) with h | h
    · have hpos : P t = W u t := (abs_of_nonneg h).symm.trans he.symm
      refine full_cell (f := P) (f' := P') (f'' := P'') hd ht ht' hpos
        (fun y => (le_abs_self _).trans (le_max_left _ _)) ?_ ?_ ?_
      · exact fun x hx => hasDerivAt_P (by linarith [hx.1]) (hx.2.trans ht')
      · exact fun x hx => hasDerivAt_P' (by linarith [hx.1]) (hx.2.trans ht')
      · exact fun x hx => active_lower hu hd' (hd.trans_le ht) hpos hx.1 (hx.2.trans ht')
    · exact negP_cell hd ht ht' hc ((abs_of_nonpos h).symm.trans he.symm)
  · have he : W u t = u * |sin (3*t)| := max_eq_right hp
    have hu₀ : 0 ≤ u := by rcases hu with rfl | rfl <;> norm_num
    have hu' : u ≤ 1 := by rcases hu with rfl | rfl <;> norm_num
    rcases le_total 0 (sin (3*t)) with h | h
    · exact sine_cell hd ht ht' hc hu' (s := u) (abs_of_nonneg hu₀).le
        (by rw [he, abs_of_nonneg h])
    · exact sine_cell hd ht ht' hc hu' (s := -u) (by rw [abs_neg, abs_of_nonneg hu₀])
        (by rw [he, abs_of_nonpos h]; ring)

theorem midpoint_half (hu : u = 0 ∨ u = 1) (hd : 0 < d) (hd' : d ≤ π/64) :
    d / 2 * W u (π/2) ≤ (∫ x in (π/2-d/2)..(π/2), W u x) + allowance u*d^3/48 := by
  have hu₀ : 0 ≤ u := by rcases hu with rfl | rfl <;> norm_num
  have hu' : u ≤ 1 := by rcases hu with rfl | rfl <;> norm_num
  have hs : |-u| ≤ u := by rw [abs_neg, abs_of_nonneg hu₀]
  have he : 3 * (π/2) = π + π/2 := by ring
  have hv : -u * sin (3*(π/2)) = W u (π/2) := by
    simp [W, P, K, he, sin_add, cos_add, max_eq_right hu₀]
  have hm : π/2 ∈ Icc (π/2-d/2) (π/2) := ⟨by linarith, le_rfl⟩
  have hi := tangent_to_W (f := fun x => -u * sin (3*x))
    (f' := fun x => 3*(-u)*cos (3*x)) (f'' := fun x => -9*(-u)*sin (3*x))
    hm (by linarith [pi_pos]) le_rfl hv (sine_W hs)
    (fun x _ => sine_deriv _ x) (fun x _ => sine_deriv' _ x)
    (fun x _ => sine_lower (hs.trans hu') (allowance_lower u) x)
  have hc : cos (3*(π/2)) = 0 := by simp [he, cos_add]
  unfold tangentArea at hi
  rw [hc] at hi
  linarith only [hi]

end Erdos1045.Box.Green.Support
