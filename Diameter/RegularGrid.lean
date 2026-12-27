module

public import Diameter.Defs
public import Diameter.RegularGridProof
public import Diameter.PerimeterKernel
import Diameter.BuildAfterWordJointPop

/-!
# Certified sine and cosine intervals and split prices

The working sine interval has width three units of 10^(-40).
Truncating to 24 decimal places costs less than two units of the
coarser scale even at exact rational angles.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.RegularGrid

open Real Perimeter

theorem piBox_holds : piBox.Holds π := QI.holds_pi.weaken (by decide +kernel)

theorem arc_holds (n k : ℕ) : (arc n k).Holds (angle n k) := by
  have h := piBox_holds.scale (k / (n : ℚ))
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_mul_eq_mul_div, mul_comm] at h
  exact h

theorem D_pos : 0 < (D : ℝ) := by norm_num [D]
theorem W_pos : 0 < (W : ℝ) := by norm_num [W]

variable {n k : ℕ}

theorem half_angle (he : Even n) (hl : 16 ≤ n) : angle n (n/2) = π/2 := by
  have hn : 0 < n := by omega
  have ht : ((n/2 : ℕ) : ℝ) * 2 = n := by
    exact_mod_cast (show (n/2)*2 = n by have := Nat.even_iff.mp he; omega)
  rw [angle, div_eq_div_iff (by positivity) two_ne_zero, mul_assoc, ht]

theorem complement (he : Even n) (hl : 16 ≤ n) (hk : k ≤ n/2) :
    angle n (n/2-k) = π/2 - angle n k := by
  rw [angle_sub n hk, half_angle he hl]

theorem cell (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) (hk : 0 < k) (hk' : k < n/2) :
    sineTest n k = true ∧ priceTest n k = true := by
  have h := valid he hl hu
  rw [correct, Bool.and_eq_true] at h
  have h' := QI.allN_iff.mp h.2 (k-1) (by omega)
  rw [Nat.sub_add_cancel hk] at h'
  rwa [Bool.and_eq_true] at h'

theorem raw_holds (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) (hk : k ≤ n/2) :
    (rawBox n k).Holds (sin (angle n k)) := by
  have h₀ := valid he hl hu
  rw [correct, Bool.and_eq_true, decide_eq_true_iff] at h₀
  have h := h₀.1
  by_cases h0 : k = 0
  · subst k
    norm_num [QI.Holds, rawBox, h.1, angle, W]
  rcases hk.eq_or_lt with heq | hlt
  · subst k
    rw [half_angle he hl, sin_pi_div_two]
    norm_num [QI.Holds, rawBox, h.2, W]
  exact ((arc_holds n k).sin 48).weaken
    (of_decide_eq_true (cell he hl hu (Nat.pos_of_ne_zero h0) hlt).1)

theorem raw_bounds (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) (hk : k ≤ n/2) :
    (raw n k : ℝ) ≤ sin (angle n k) * W ∧ sin (angle n k) * W ≤ (raw n k : ℝ) + 3 := by
  have h := raw_holds he hl hu hk
  simp only [QI.Holds, rawBox, Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_ofNat,
    div_le_iff₀ W_pos, le_div_iff₀ W_pos] at h
  exact h

theorem S_spec (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) (hk : k ≤ n/2) :
    (S n k : ℝ) ≤ sin (angle n k) * D ∧ sin (angle n k) * D ≤ (S n k : ℝ) + 2 := by
  obtain ⟨ha,hb⟩ := raw_bounds he hl hu hk
  have h₁ : (S n k : ℝ) * 10^16 ≤ raw n k := by
    exact_mod_cast (Nat.div_mul_le_self (raw n k) (10^16))
  have h₂ : (raw n k : ℝ) < ((S n k : ℝ) + 1) * 10^16 := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (by decide : 0 < 10^16)).mp
      (Nat.lt_succ_self (raw n k / 10^16))
  norm_num only [W, D, Nat.cast_pow, Nat.cast_ofNat] at ha hb ⊢
  constructor <;> linarith only [ha,hb,h₁,h₂]

theorem C_spec (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) (hk : k ≤ n/2) :
    (C n k : ℝ) ≤ cos (angle n k) * D ∧ cos (angle n k) * D ≤ (C n k : ℝ) + 2 := by
  have h := S_spec he hl hu (Nat.sub_le (n/2) k)
  rw [complement he hl hk, sin_pi_div_two_sub] at h
  exact h

theorem sine_lower (hl : 16 ≤ n) (hu : n ≤ 126) (hk : k ∈ layers n) :
    1/100 ≤ sin (angle n k) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨hk₁,hk₂⟩ := mem_layers.mp hk
  refine le_trans ?_ (Real.mul_le_sin (angle_pos hk₁).le (angle_le hk₂))
  have hp := pi_pos
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  have h₂ : (n : ℝ) ≤ 126 := by exact_mod_cast hu
  rw [angle, show 2 / π * (π * (k : ℝ) / n) = 2 * k / n by field_simp]
  rw [le_div_iff₀ hn]
  linarith

theorem S_pos (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) (hk : k ∈ layers n) :
    0 < S n k := by
  have h := (S_spec he hl hu (mem_layers.mp hk).2).2
  have hp := mul_le_mul_of_nonneg_right (sine_lower hl hu hk) D_pos.le
  have hd : 200 < (D : ℝ) := by norm_num [D]
  exact_mod_cast (show (0 : ℝ) < S n k by linarith only [h,hp,hd])

theorem price_spec (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126)
    (hk : 0 < k) (hk' : k < n/2) : Simple (angle n k) (price n k) := by
  let : NeZero n := ⟨by omega⟩
  have h := (cell he hl hu hk hk').2
  unfold priceTest at h
  obtain ⟨hp,hb,hOK,hexp⟩ := of_decide_eq_true h
  have hs := (raw_holds he hl hu hk'.le).2
  have hc := (raw_holds he hl hu (Nat.sub_le (n/2) k)).1
  rw [complement he hl hk'.le, sin_pi_div_two_sub] at hc
  have hs' := sin_angle_pos hk hk'.le
  have hp' : 0 < (qPrice n k : ℝ) := Rat.cast_pos.mpr hp
  have hq : (qPrice n k : ℝ) = price n k := by simp [qPrice, price]
  rw [← hq]
  constructor
  · have hbr := Rat.cast_le (K := ℝ) |>.mpr hb
    rw [Rat.cast_pow, Rat.cast_mul] at hbr
    exact (pow_le_pow_left₀ hs'.le hs 2).trans (hbr.trans
      (mul_le_mul_of_nonneg_left hc hp'.le))
  · have harg : sin (angle n k) * (π / 2 - angle n k) ≤
        (qPrice n k : ℝ) * (expArg n k : ℝ) := by
      have ha := (arc_holds n (n/2-k)).2
      rw [complement he hl hk'.le] at ha
      rw [expArg, Rat.cast_div, Rat.cast_mul, mul_div_cancel₀ _ hp'.ne']
      exact mul_le_mul hs ha (sub_nonneg.mpr (angle_le hk'.le)) (hs'.le.trans hs)
    have he₁ := ((QI.holds_point _).exp (expDepth n k) hOK).2
    have he₂ := Rat.cast_le (K := ℝ) |>.mpr hexp
    rw [Rat.cast_mul, Rat.cast_add] at he₂
    have he₃ : exp (expArg n k : ℝ) ≤ 1 + cos (angle n k) / (qPrice n k : ℝ) := by
      apply le_of_mul_le_mul_right _ hp'
      rw [add_mul, one_mul, div_mul_cancel₀ _ hp'.ne']
      exact (mul_le_mul_of_nonneg_right he₁ hp'.le).trans
        (he₂.trans (add_le_add le_rfl hc))
    exact harg.trans (mul_le_mul_of_nonneg_left
      ((le_log_iff_exp_le ((exp_pos _).trans_le he₃)).mpr he₃) hp'.le)

end Erdos1045.RegularGrid
