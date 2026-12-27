module

public import Diameter.SmallSecants

/-!
# Divided differences for the cosine in the smooth chord bound
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Smooth

open Set Real

variable {a b z : ℝ}

theorem cosine : Law (Icc 0 π) cos (fun x => -sin x) (fun x => -cos x) :=
  ⟨convex_Icc _ _,fun x _ => hasDerivAt_cos x,fun x _ => (hasDerivAt_sin x).neg⟩

theorem increasing_neg_cos : MonotoneOn (fun x => -cos x) (Icc 0 π) :=
  fun _ hu _ hv h => neg_le_neg (cos_le_cos_of_nonneg_of_le_pi hu.1 hv.2 h)

theorem rem_lower (ha : a ∈ Icc 0 π) (hz : z ∈ Icc 0 π) (hb : b ∈ Icc 0 π)
    (hbz : b ≤ z) (hne : b ≠ a) :
    rem cos (fun x => -sin x) a b / (b-a)^2 * (z-a)^2 ≤ rem cos (fun x => -sin x) a z := by
  have hr := cosine.compare cosine ha hb ha hz ((z-a)^2) ((b-a)^2) fun t ht => by
    have hc := increasing_neg_cos (cosine.chord_mem ha hb ht) (cosine.chord_mem ha hz ht)
      (add_le_add_right (mul_le_mul_of_nonneg_right (show b-a ≤ z-a by linarith) ht.1) a)
    rw [mul_comm ((z-a)^2) ((b-a)^2)]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
  linarith

def curve (upper : Bool) (a b : ℝ) (near : Bool) : ℝ :=
  if near = true ∨ b = a then -cos (if upper then max a b else min a b) / 2
  else (cos b - cos a + (b-a)*sin a)/(b-a)^2

theorem cos_upper (ha : a ∈ Icc 0 π) (hz : z ∈ Icc 0 π) (hb : b ∈ Icc 0 π)
    (hzb : z ≤ b) (near : Bool) :
    cos z - cos a ≤ -sin a * (z-a) + curve true a b near * (z-a)^2 := by
  unfold curve
  split
  · simp only [ite_true]
    have hb' : max a b ∈ Icc 0 π := ⟨ha.1.trans (le_max_left _ _),max_le ha.2 hb.2⟩
    have hr := cosine.upper ha hz (-cos (max a b)/2) fun t ht => by
      rw [mul_div_cancel₀ _ two_ne_zero]
      apply increasing_neg_cos (cosine.chord_mem ha hz ht) hb'
      nlinarith [ht.1,ht.2,le_max_left a b,le_max_right a b,
        mul_nonneg (sub_nonneg.mpr (le_max_left a b)) (sub_nonneg.mpr ht.2),
        mul_nonneg (sub_nonneg.mpr (hzb.trans (le_max_right a b))) ht.1]
    unfold rem at hr
    linarith
  next h =>
    have hr := cosine.increasing ha hz hb hzb (fun e => h (.inr e)) increasing_neg_cos
    unfold rem at hr
    rw [neg_mul _ (b-a),sub_neg_eq_add,mul_comm (sin a) (b-a)] at hr
    linarith

theorem cos_lower (ha : a ∈ Icc 0 π) (hz : z ∈ Icc 0 π) (hb : b ∈ Icc 0 π)
    (hbz : b ≤ z) (near : Bool) :
    -sin a * (z-a) + curve false a b near * (z-a)^2 ≤ cos z - cos a := by
  unfold curve
  split
  · simp only [Bool.false_eq_true,ite_false]
    have hb' : min a b ∈ Icc 0 π := ⟨le_min ha.1 hb.1,(min_le_left _ _).trans ha.2⟩
    have hr := cosine.lower ha hz (-cos (min a b)/2) fun t ht => by
      rw [mul_div_cancel₀ _ two_ne_zero]
      apply increasing_neg_cos hb' (cosine.chord_mem ha hz ht)
      nlinarith [ht.1,ht.2,min_le_left a b,min_le_right a b,
        mul_nonneg (sub_nonneg.mpr (min_le_left a b)) (sub_nonneg.mpr ht.2),
        mul_nonneg (sub_nonneg.mpr ((min_le_right a b).trans hbz)) ht.1]
    unfold rem at hr
    linarith
  next h =>
    have hr := rem_lower ha hz hb hbz (fun e => h (.inr e))
    unfold rem at hr
    rw [neg_mul _ (b-a),sub_neg_eq_add,mul_comm (sin a) (b-a)] at hr
    linarith

end Erdos1045.Sine.Smooth
