module

public import Diameter.PerimeterIntegral
public import Diameter.PerimeterActive
public import Diameter.BaseMidpoint
import Diameter.BuildAfterSmallSixBands

/-!
# Support on a quarter grid

The midpoint comparison and the integral use the same positive truncation at
half the mesh. Keeping the primitive there gives a linear saving that absorbs
the discrete support corrections.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green

open Real

namespace Support

variable {m : ℕ} {u : ℝ}

theorem mesh (hm : 64 ≤ m) : 0 < b m ∧ b m ≤ π/64 := by
  have hm' : (64:ℝ) ≤ m := by exact_mod_cast hm
  unfold b
  exact ⟨div_pos pi_pos (by linarith), div_le_div_of_nonneg_left pi_pos.le (by norm_num) hm'⟩

theorem midpoint (hm : 64 ≤ m) (hu : u = 0 ∨ u = 1) :
    b m * starred m (fun j => W u (b m * j)) ≤
      (∫ x in (b m/2)..(π/2), W u x) + (π/2)*allowance u*b m^2/24 := by
  obtain ⟨hd, hd'⟩ := mesh hm
  exact composite_midpoint (f := W u) (C := allowance u) hm
    (W_cont u (by positivity) le_rfl)
    (fun _ ht ht' => midpoint_full hu hd hd' ht ht')
    (midpoint_half hu hd hd') (by linarith [allowance_lower u])

end Support

open Support

/-- Uniform support bounds including the grid and diagonal correction. -/
theorem support_midpoint {m : ℕ} {u : ℝ} (hm : 64 ≤ m) (hu : u = 0 ∨ u = 1) :
    b m * starred m (fun j => W u (b m * j)) + 0.731 * b m ≤
      if u = 0 then 0.794 else 1.2136 := by
  obtain ⟨hd, hd'⟩ := mesh hm
  have hh : 0 < b m/2 := by positivity
  have hh' : b m/2 ≤ π/128 := by linarith
  have hπ : π ≤ 3.1416 := by linarith [pi_lt_d4]
  have hb : b m ≤ 0.04909 := by linarith
  have he := mul_le_mul hπ hb hd.le (by norm_num)
  have ht := mul_le_mul_of_nonneg_right he hd.le
  have ha := midpoint hm hu
  rcases hu with rfl | rfl
  · rw [show allowance 0 = 412 by norm_num [allowance]] at ha
    rw [ite_eq_left rfl]
    linarith only [ha, hb, ht, integral_W_zero hh hh']
  · rw [show allowance 1 = 122 by norm_num [allowance]] at ha
    rw [ite_eq_right (by norm_num : (1:ℝ) ≠ 0)]
    linarith only [ha, hb, ht, integral_W_one hh hh']

end Erdos1045.Box.Green
