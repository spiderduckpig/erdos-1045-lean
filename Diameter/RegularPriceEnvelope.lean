module

public import Diameter.Defs
public import Diameter.RegularPrice
public import Diameter.PerimeterSine

/-!
# Linear envelope for the sine-weighted price

The squared sinc factor decreases on each cell while the proposed upper
bound increases. Thus the price at the right endpoint can be checked
against the elementary sine bound at the left endpoint.
-/

@[expose] public section

namespace Erdos1045.Perimeter

open Real

namespace ShortPrice

def envelopeTest (i : ℕ) : Bool :=
  decide ((5 * 4096 ^ 2 - 7 * i ^ 2) ^ 2 * priceNum (i+1) * (10000 * 4096) ≤
    (3492 * 4096 + 43000 * i) * ((5 * 4096 ^ 2) ^ 2 * 10 ^ 12))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem envelopeTests : QI.allN envelopeTest 1024 = true := by
  decide +kernel

theorem envelope_left {i : ℕ} (hi : i < 1024) :
    (1 - 1.4 * ((i : ℝ) / 4096) ^ 2) ^ 2 * ((priceNum (i+1) : ℝ) / 10^12) ≤
      3492/10000 + 43/10 * ((i : ℝ) / 4096) := by
  have h := QI.allN_iff.mp envelopeTests i hi
  unfold envelopeTest at h
  have hc := of_decide_eq_true h
  have hs : 7 * i^2 ≤ 5 * 4096^2 := by
    exact (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hi.le 2)).trans (by decide)
  have ht := Nat.cast_le (α := ℝ) |>.mpr hc
  norm_num at hs
  push_cast at ht
  rw [Nat.cast_sub hs] at ht
  push_cast at ht
  norm_num
  linarith only [ht]

end ShortPrice

theorem priceIndex_lower {n l : ℕ} [NeZero n] (hl : 0 < l) (h : 4*l ≤ n) :
    ((((4096*l+n-1)/n - 1 : ℕ) : ℝ) / 4096) < (l : ℝ) / n := by
  let k := (4096*l+n-1)/n
  obtain ⟨_, _, _, hhi⟩ := priceIndex_spec hl h
  have hn := NeZero.pos n
  have hk : (k-1) * n < 4096 * l := by
    rw [Nat.sub_mul, one_mul]
    change k * n < 4096 * l + n at hhi
    omega
  rw [div_lt_div_iff₀ (by positivity) (by positivity), mul_comm (l : ℝ)]
  exact_mod_cast hk

/-- The upper price bound leaves a uniform margin of 0.0008 in the intercept. -/
theorem priceNum_envelope_strong {n l : ℕ} [NeZero n] (hl : 0 < l) (h : 4*l ≤ n) :
    sin (angle n l) ^ 2 * ((priceNum ((4096*l+n-1)/n) : ℝ) / 10^12) ≤
      (angle n l)^2 * (3492/10000 + 43/10 * ((l : ℝ) / n)) := by
  let k := (4096*l+n-1)/n
  let y := ((k - 1 : ℕ) : ℝ) / 4096
  let x := (l : ℝ) / n
  obtain ⟨hk, hk', _, _⟩ := priceIndex_spec hl h
  have hy : 0 ≤ y := by unfold y; positivity
  have hyx : y ≤ x := (priceIndex_lower hl h).le
  have hn := NeZero.pos n
  have hx : x ≤ 1/4 := by
    unfold x
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast h
  have hs : sin (angle n l) ≤ angle n l * (1 - 1.4*y^2) := by
    have he : angle n l = π*x := by rw [angle, show x = (l : ℝ) / n from rfl, mul_div_assoc]
    rw [he]
    refine (sin_pi_upper (hy.trans hyx) hx).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg pi_pos.le (hy.trans hyx))
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyx 2)
      (by norm_num)) _
  have hb := ShortPrice.envelope_left (i := k - 1) (by change k ≤ 1024 at hk'; omega)
  rw [Nat.sub_add_cancel hk] at hb
  have hsin := sin_angle_pos (n := n) hl (by omega)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsin.le hs 2)
    (by positivity : 0 ≤ (priceNum k : ℝ) / 10 ^ 12)).trans ?_
  rw [mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact hb.trans (add_le_add_right (mul_le_mul_of_nonneg_left hyx (by norm_num)) _)

theorem priceNum_envelope {n l : ℕ} [NeZero n] (hl : 0 < l) (h : 4*l ≤ n) :
    sin (angle n l) ^ 2 * ((priceNum ((4096*l+n-1)/n) : ℝ) / 10^12) ≤
      (angle n l)^2 * (35/100 + 43/10 * ((l : ℝ) / n)) :=
  (priceNum_envelope_strong hl h).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (by norm_num) _) (sq_nonneg _))

end Erdos1045.Perimeter
