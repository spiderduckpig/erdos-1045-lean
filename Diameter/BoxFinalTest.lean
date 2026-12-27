module

public import Diameter.Defs
public import Diameter.BoxCriterion
public import Diameter.BoxSupportStarred
public import Diameter.TailGreen
public import Diameter.FrozenGreen
public import Diameter.EvenGreen
public import Diameter.PerimeterSupport

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green

open Real Word

variable {m : ℕ}

theorem support_projection (hm : 64 ≤ m)
    {u r t : ℝ} (hu : u = 0 ∨ u = 1) (hr : 0.93 * rho m < r)
    (ht : 0 < t) (ht' : (if u = 0 then (0.794 : ℝ) else 1.2136) ≤ 0.93 * t) :
    J m (scale m) (scale m * u) - zeta m 27 < r * (scale m * t) := by
  have hu' : 0 ≤ u := by rcases hu with rfl | rfl <;> norm_num
  have h₀ := (support_starred hm (green_bounds hm) hu').trans ((support_midpoint hm hu).trans ht')
  have hρ : 0 < rho m := lt_of_lt_of_le (by norm_num) (rho_ge_one hm)
  have hs := green_scale_pos (show 2 ≤ m by omega)
  rw [div_le_iff₀ (mul_pos hρ hs)] at h₀
  linarith only [h₀, mul_lt_mul_of_pos_right hr (mul_pos hs ht)]

theorem locate_test [NeZero m] (hm : 64 ≤ m) : Frozen.LocateTest m 27 := by
  intro s hs hl hf
  have h := Tail.concentration hm hl
  unfold mode at h
  have hp := green_scale_pos (show 2 ≤ m by omega)
  refine located_of_support hs hf hp.le ?_ ?_
  · simpa only [mul_zero] using support_projection hm (u := 0) (Or.inl rfl)
      h (show (0 : ℝ) < 0.86 by norm_num) (by norm_num)
  · simpa only [mul_one] using support_projection hm (u := 1) (Or.inr rfl)
      h (show (0 : ℝ) < 1.3065 by norm_num) (by norm_num)

theorem sign_test_large [NeZero m] (hm : 64 ≤ m) :
    Frozen.SignTest m :=
  Frozen.sign_test hm (EvenTrial.kernel_test_large hm) (EvenTrial.price_large hm)
    (locate_test hm)

end Erdos1045.Box.Green
