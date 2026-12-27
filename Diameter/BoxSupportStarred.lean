module

public import Diameter.Defs
public import Diameter.BoxError
public import Diameter.BoxSupportPair
public import Diameter.OddGreenPrice

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green

open Real Finset

variable {m : ℕ}

theorem sample_le (m : ℕ) (u : ℝ) (j : ℕ) :
    sample m u j ≤ W u (b m * j) + 2 * |err m j| := by
  have ht : cos (3 * (b m * j)) - 2 * (kernel (2 * m) j / scale m) =
      P (b m * j) - 2 * err m j := by
    unfold P err
    ring
  unfold sample W
  rw [ht]
  refine max_le ?_ ?_
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    exact add_le_add (le_max_left _ _) le_rfl
  · exact (le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))

theorem starred_le {f g r : ℕ → ℝ} (hf : ∀ j, f j ≤ g j + 2 * r j) :
    starred m f ≤ starred m g + 2 * starred m r := by
  have hs := sum_le_sum (s := Icc 1 (h m)) (fun j _ => hf j)
  rw [sum_add_distrib, ← mul_sum] at hs
  simp only [starred]
  split
  · linarith only [hs, hf (m / 2)]
  · linarith only [hs]

theorem support_starred (hm : 64 ≤ m) (he : Bounds m) {u : ℝ} (hu : 0 ≤ u) :
    (J m (scale m) (scale m * u) - zeta m 27) / (rho m * scale m) ≤
      b m * starred m (fun j => W u (b m * j)) + 0.731 * b m := by
  have hr : 0 < rho m := lt_of_lt_of_le (by norm_num) (rho_ge_one hm)
  have hs := green_scale_pos (show 2 ≤ m by omega)
  have hb := (green_b_bound hm).1
  have ht : starred m (sample m u) ≤ starred m (fun j => W u (b m * j)) + 0.547 :=
    (starred_le (r := fun j => |err m j|) (sample_le m u)).trans
      (by gcongr; exact green_error_starred hm he)
  have hd := diagonal_cancel hm (scale m * u)
  rw [J_split (by omega) hu, add_sub_right_comm, add_div, mul_div_cancel_left₀ _
    (mul_pos hr hs).ne']
  linarith only [hd, mul_le_mul_of_nonneg_left ht hb.le]

end Erdos1045.Box.Green
