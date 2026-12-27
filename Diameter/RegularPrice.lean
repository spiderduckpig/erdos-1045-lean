module

public import Diameter.Defs
public import Diameter.RegularPriceTests
public import Diameter.PerimeterKernel

/-!
# Certified upper prices for angles up to π/4

Choose the smallest grid point above the given argument. The endpoint
test bounds the exponential at an upper estimate for (π/2 − c)/p.
Monotonicity then transfers both price inequalities to the given angle.
-/

@[expose] public section

namespace Erdos1045.Perimeter

open Real

namespace ShortPrice

theorem piBox_holds : piBox.Holds π := QI.holds_pi.weaken (by decide +kernel)

theorem arc_holds (k : ℕ) : (arc k).Holds (angle 4096 k) := by
  have h := piBox_holds.scale (k / (4096 : ℚ))
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, div_mul_eq_mul_div, mul_comm] at h
  simpa only [arc, angle, Nat.cast_ofNat] using h

theorem half_pi_holds : (piBox.scale (1/2)).Holds (π / 2) := by
  have h := piBox_holds.scale (1/2)
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, show (1 : ℝ) / 2 * π = π / 2 by ring] at h
  exact h

theorem good_price {a : ℝ} {k : ℕ} (ha : 0 < a) (hac : a ≤ angle 4096 k)
    (hc : angle 4096 k < π / 2) (h : test k = true) :
    Simple a (sin a * (p k : ℝ)) := by
  unfold test at h
  obtain ⟨hp, ht, hOK, he⟩ := of_decide_eq_true h
  have hs : (s k).Holds (sin (angle 4096 k)) := (arc_holds k).sin 14
  have hc' : (c k).Holds (cos (angle 4096 k)) := (arc_holds k).cos 14
  have hp' : 0 < (p k : ℝ) := Rat.cast_pos.mpr hp
  have hs' := sin_pos_of_pos_of_lt_pi (ha.trans_le hac) (hc.trans (by linarith [pi_pos]))
  have hb := mul_pos hp' hs'
  refine simple_of_upper ha hac hc hp' (hs.le_of_hi_le_lo (hc'.scale (p k)) ht) ?_
  have hu := (half_pi_holds.sub (arc_holds k)).2
  have hu' : π / 2 - angle 4096 k ≤ (p k : ℝ) * t k := by
    rw [t, Rat.cast_div, mul_div_cancel₀ _ hp'.ne']
    exact hu
  have hExp := ((hs.scale (p k)).mul ((QI.holds_point _).exp (depth k) hOK)).le_of_hi_le_lo
    ((hs.scale (p k)).add hc') he
  have hlog : exp (t k : ℝ) ≤ 1 + cos (angle 4096 k) / (sin (angle 4096 k) * (p k : ℝ)) := by
    apply le_of_mul_le_mul_left _ hb
    rw [mul_comm (sin _) (p k : ℝ), mul_add, mul_one, mul_div_cancel₀ _ hb.ne']
    exact hExp
  exact hu'.trans (mul_le_mul_of_nonneg_left
    ((le_log_iff_exp_le ((exp_pos _).trans_le hlog)).mpr hlog) hp'.le)

end ShortPrice

/-- The price index rounds 4096 l/n upward. -/
theorem priceIndex_spec {n l : ℕ} [NeZero n] (hl : 0 < l) (h : 4 * l ≤ n) :
    let k := (4096 * l + n - 1) / n
    1 ≤ k ∧ k ≤ 1024 ∧ 4096 * l ≤ k * n ∧ k * n < 4096 * l + n := by
  have hn := NeZero.pos n
  let k := (4096 * l + n - 1) / n
  have hi : k * n ≤ 4096 * l + n - 1 := Nat.div_mul_le_self _ _
  have lo : 4096 * l + n - 1 < (k + 1) * n :=
    (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
  rw [Nat.add_mul, one_mul] at lo
  have hi' : k < 1025 := by
    apply (Nat.div_lt_iff_lt_mul hn).mpr
    omega
  have hk : 1 ≤ k := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, zero_mul] at lo
    omega
  have hboth : ∀ m : ℕ, m ≤ 4096 * l + n - 1 → 4096 * l + n - 1 < m + n →
      4096 * l ≤ m ∧ m < 4096 * l + n := by intros; omega
  exact ⟨hk, Nat.le_of_lt_succ hi', hboth _ hi lo⟩

theorem priceNum_spec {n l : ℕ} [NeZero n] (hl : 0 < l) (h : 4 * l ≤ n) :
    Simple (angle n l) (sin (angle n l) *
      ((priceNum ((4096*l+n-1)/n) : ℝ) / 10^12)) := by
  let k := (4096 * l + n - 1) / n
  obtain ⟨hk, hk', hlo, _⟩ := priceIndex_spec hl h
  have hn := NeZero.pos n
  have ha : 0 < angle n l := by unfold angle; positivity
  have hac : angle n l ≤ angle 4096 k := by
    unfold angle
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ pi_pos.le
    rw [mul_comm]
    exact_mod_cast hlo
  have hc : angle 4096 k < π / 2 := by
    unfold angle
    rw [div_lt_div_iff₀ (by positivity) (by positivity), mul_assoc]
    apply (mul_lt_mul_iff_right₀ pi_pos).mpr
    exact_mod_cast (show k * 2 < 4096 by omega)
  have hp := ShortPrice.good_price ha hac hc (ShortPrice.test_all hk hk')
  simpa only [ShortPrice.p, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    using hp

end Erdos1045.Perimeter
