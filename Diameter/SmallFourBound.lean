module

public import Diameter.SmallDistance

@[expose] public section

noncomputable section

namespace Erdos1045.Small

/-- The normalized squared length of a short edge of the extremal kite. -/
def t : ℝ := 2 - Real.sqrt 3

theorem t_sq : t ^ 2 = 7 - 4 * Real.sqrt 3 := by
  unfold t
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem t_pos : 0 < t := by
  unfold t
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem t_lt_half : t < 1/2 := by
  unfold t
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

theorem t_rel : t ^ 2 = 4*t - 1 := by
  rw [t_sq, t]
  ring

/-- Sharp two-variable inequality common to both spanning trees. -/
theorem pair_rigid {a b v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hav : a ≤ v) (hbv : b ≤ v) (hv : v ≤ 1)
    (h : 3*a*b ≤ (v-a-b)^2) (he : t^2 ≤ a*b) :
    a = t ∧ b = t ∧ v = 1 := by
  have hsum : a+b ≤ v := by
    by_contra hn
    have hp : 0 < a+b-v := by linarith
    have h1 : a+b-v ≤ a := by linarith
    have h2 : a+b-v ≤ b := by linarith
    have h3 := mul_le_mul h1 h2 hp.le ha
    nlinarith [sq_pos_of_pos hp]
  have hlo : 2*t ≤ a+b := by
    nlinarith [t_pos, sq_nonneg (a-b)]
  have hup : 1-2*t ≤ v-a-b := by
    nlinarith [t_rel, t_lt_half]
  have hv' : v = 1 := by linarith
  have hab : a = b := by
    have hs : a+b = 2*t := by linarith
    nlinarith [congrArg (fun x : ℝ => x^2) hs, sq_nonneg (a-b)]
  exact ⟨by linarith, by linarith, hv'⟩

theorem pair_bound {a b v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hav : a ≤ v) (hbv : b ≤ v) (hv : v ≤ 1)
    (h : 3*a*b ≤ (v-a-b)^2) : a*b ≤ t^2 := by
  rcases le_total (a*b) (t^2) with hlt | he
  · exact hlt
  obtain ⟨rfl, rfl, _⟩ := pair_rigid ha hb hav hbv hv h he
  exact le_of_eq (sq t).symm

/-- On the diameter path 01,12,23 the nonedges are 02,13,03. -/
theorem path_residual (x y z : ℝ) :
    (1-x*y-z)^2 - 3*(x*y)*z =
      -gram 1 x z 1 y 1 + x*y*(1-x)*(1-y) := by
  unfold gram
  ring

theorem path_bound {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx' : x ≤ 1) (hy' : y ≤ 1) (hz' : z ≤ 1)
    (hg : gram 1 x z 1 y 1 = 0) : x*y*z ≤ t^2 := by
  apply pair_bound (mul_nonneg hx hy) hz ((mul_le_of_le_one_left hy hx').trans hy') hz' le_rfl
  rw [← sub_nonneg, path_residual, hg, neg_zero, zero_add]
  exact mul_nonneg (mul_nonneg (mul_nonneg hx hy) (sub_nonneg.mpr hx')) (sub_nonneg.mpr hy')

/-- On the diameter star with center 0 take the longest leaf chord as the last. -/
theorem star_residual (x y z : ℝ) :
    (z-x-y)^2 - 3*x*y = -gram 1 1 1 x y z + x*y*(1-z) := by
  unfold gram
  ring

theorem star_bound_max {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxz : x ≤ z) (hyz : y ≤ z) (hz' : z ≤ 1)
    (hg : gram 1 1 1 x y z = 0) : x*y*z ≤ t^2 := by
  refine le_trans (mul_le_of_le_one_right (mul_nonneg hx hy) hz') ?_
  apply pair_bound hx hy hxz hyz hz'
  rw [← sub_nonneg, star_residual, hg, neg_zero, zero_add]
  exact mul_nonneg (mul_nonneg hx hy) (sub_nonneg.mpr hz')

theorem star_bound {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx' : x ≤ 1) (hy' : y ≤ 1) (hz' : z ≤ 1)
    (hg : gram 1 1 1 x y z = 0) : x*y*z ≤ t^2 := by
  have hm : (x ≤ z ∧ y ≤ z) ∨ (y ≤ x ∧ z ≤ x) ∨ (z ≤ y ∧ x ≤ y) := by
    rcases le_total x y with hxy | hyx
    · rcases le_total y z with hyz | hzy
      · exact .inl ⟨hxy.trans hyz, hyz⟩
      · exact .inr (.inr ⟨hzy, hxy⟩)
    · rcases le_total x z with hxz | hzx
      · exact .inl ⟨hxz, hyx.trans hxz⟩
      · exact .inr (.inl ⟨hyx, hzx⟩)
  rcases hm with ⟨hxz,hyz⟩ | ⟨hyx,hzx⟩ | ⟨hzy,hxy⟩
  · exact star_bound_max hx hy hxz hyz hz' hg
  · rw [show x*y*z = y*z*x by ring]
    apply star_bound_max hy hz hyx hzx hx'
    rw [show gram 1 1 1 y z x = gram 1 1 1 x y z by unfold gram; ring, hg]
  · rw [show x*y*z = z*x*y by ring]
    apply star_bound_max hz hx hzy hxy hy'
    rw [show gram 1 1 1 z x y = gram 1 1 1 x y z by unfold gram; ring, hg]

theorem delta_four_path {z : Fin 4 → ℂ} (hf : Feasible z)
    (h01 : d (z 0) (z 1) = 1) (h12 : d (z 1) (z 2) = 1) (h23 : d (z 2) (z 3) = 1) :
    Δ z ≤ 4096 * t^2 := by
  have hg := gram_zero (z 0) (z 1) (z 2) (z 3)
  rw [h01, h12, h23] at hg
  rw [delta_four, h01, h12, h23, one_mul, mul_one, mul_one, mul_right_comm]
  exact mul_le_mul_of_nonneg_left (path_bound (d_nonneg _ _) (d_nonneg _ _) (d_nonneg _ _)
    (d_le hf 0 2) (d_le hf 1 3) (d_le hf 0 3) hg) (by norm_num)

theorem delta_four_star {z : Fin 4 → ℂ} (hf : Feasible z)
    (h01 : d (z 0) (z 1) = 1) (h02 : d (z 0) (z 2) = 1) (h03 : d (z 0) (z 3) = 1) :
    Δ z ≤ 4096 * t^2 := by
  have hg := gram_zero (z 0) (z 1) (z 2) (z 3)
  rw [h01, h02, h03] at hg
  simp only [delta_four, h01, h02, h03, one_mul]
  exact mul_le_mul_of_nonneg_left (star_bound (d_nonneg _ _) (d_nonneg _ _) (d_nonneg _ _)
    (d_le hf 1 2) (d_le hf 1 3) (d_le hf 2 3) hg) (by norm_num)

end Erdos1045.Small
