module

public import Diameter.Defs
public import Diameter.TailMass
import Diameter.BuildAfterFrozenDeviation

/-!
# Three uniform angular slopes on actual cosine-kernel fields
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Tail

open Finset Spectral

variable {n : ℕ} [NeZero n] {C S Q : ℝ}

theorem mean_omega (g θ : Fin n → ℝ) :
    mean (fun i => |g i| * omegaField θ i) =
      (∑ i, |grid g i| * forward (grid θ) i) / 2 := by
  rw [mean, mul_sum, sum_div]
  refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun i => ?_
  change _ = |grid g (ZMod.finEquiv n i)| * forward (grid θ) (ZMod.finEquiv n i) / 2
  rw [omegaField, grid_apply, forward, grid_apply, ← map_one (ZMod.finEquiv n),
    ← map_add, grid_apply]
  have hn := NeZero.ne (n : ℝ)
  field_simp

/-- The same angular dual estimate accepts either a variance bound or a joint
multiplier bound for the mass of the centered absolute potential. -/
theorem slope_of_mass (g θ : Fin n → ℝ) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hθ : energy (realList (grid θ)) ≤ S ^ 2)
    (hm : angularMass g ≤ C ^ 2 * (n : ℝ)⁻¹ / 8) :
    mean (fun i => |g i| * omegaField θ i) ≤ C * S / n := by
  let K (k : ZMod n) := (k.val : ℝ) * (n - (k.val : ℝ))
  let Y (k : ZMod n) := ‖hat (realList (grid θ)) k‖
  let Z (k : ZMod n) := sine n k.val
  let H := centeredHat g
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hK (k : ZMod n) : 0 ≤ K k :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast k.val_lt.le))
  have he : (∑ k, K k * Y k ^ 2) ≤ 2 * (n : ℝ)⁻¹ * S ^ 2 := by
    rw [energy_eq_sum] at hθ
    have ht := mul_le_mul_of_nonneg_left hθ (by positivity : 0 ≤ 2 * (n : ℝ)⁻¹)
    rw [← mul_assoc, show 2 * (n : ℝ)⁻¹ * (n / 2) = 1 by field_simp, one_mul] at ht
    exact ht
  have hl : (∑ k, 4 * ((n : ℝ)⁻¹) ^ 2 * (Z k * H k ^ 2)) ≤
      4 * ((n : ℝ)⁻¹) ^ 2 * (C ^ 2 * (n : ℝ)⁻¹ / 8) := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  have hpt (i : ZMod n) (_ : i ∈ univ) :
      (Z i * Y i * H i) ^ 2 ≤ (K i * Y i ^ 2) *
        (4 * ((n : ℝ)⁻¹) ^ 2 * (Z i * H i ^ 2)) := by
    have hi : Z i ≤ 4 * ((n : ℝ)⁻¹) ^ 2 * K i := sine_weight i
    have hz : 0 ≤ Z i := sine_nonneg i
    linarith only [mul_le_mul_of_nonneg_right hi
      (mul_nonneg hz (mul_nonneg (sq_nonneg (Y i)) (sq_nonneg (H i))))]
  have hpos (i : ZMod n) (_ : i ∈ univ) :
      0 ≤ 4 * ((n : ℝ)⁻¹) ^ 2 * (Z i * H i ^ 2) :=
    mul_nonneg (by positivity) (mul_nonneg (sine_nonneg _) (sq_nonneg _))
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => mul_nonneg (hK i) (sq_nonneg (Y i))) hpos hpt
  have hcs : (∑ k, Z k * Y k * H k) ≤ C * S * ((n : ℝ)⁻¹) ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    exact (hc.trans (mul_le_mul he hl (sum_nonneg hpos) (by positivity))).trans_eq (by ring)
  have ht := (spectral_pairing (grid θ) (grid g)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hcs (by norm_num : (0 : ℝ) ≤ 2)) hn.le)
  rw [mean_omega, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact ((le_abs_self _).trans ht).trans_eq (by field_simp)

theorem support_slope (he : Even n) (hn : 128 ≤ n) (q θ : Fin n → ℝ)
    (hQ : 0 ≤ Q) (hq : mean (fun i => q i ^ 2) ≤ Q ^ 2) (hS : 0 ≤ S)
    (hθ : energy (realList (grid θ)) ≤ S ^ 2) :
    mean (fun i => |Box.T q i| * omegaField θ i) ≤ 6.29 * 0.355 * Q * S / n := by
  apply slope_of_mass _ _ (by positivity) hS hθ
  refine (angular_mass_T he hn q).trans ?_
  have hb := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 0.62 * (n : ℝ)⁻¹)
  linarith only [hb, mul_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹) (sq_nonneg Q)]

theorem signed_moments (he : Even n) (hn : 128 ≤ n) (s : Fin n → Bool) :
    mean (fun i => Box.T (Box.field s) i ^ 2) ≤ 0.251 * (2 * Box.score s) ∧
    2 * Box.score s ≤ 1.571 * mean (fun i => |Box.T (Box.field s) i|) := by
  refine ⟨mean_T_sq he hn _, ?_⟩
  rw [Box.score, ← mean_self_T, ← mean_mul]
  refine mean_le fun i => ?_
  have ha := (Box.field_sign s).inBox (Box.amplitude_pos (by omega : 2 ≤ n)).le i
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right (ha.trans (amplitude_bounds_128 hn).2) (abs_nonneg _)))

theorem signed_variance (he : Even n) (hn : 128 ≤ n) (s : Fin n → Bool) :
    (∑ k, centeredHat (Box.T (Box.field s)) k ^ 2) ≤ 0.198 ^ 2 := by
  rw [centered_sq]
  obtain ⟨hu, hl⟩ := signed_moments he hn s
  linarith only [hu, hl, sq_nonneg
    (mean (fun i => |Box.T (Box.field s) i|) - 0.251 * 1.571 / 2)]

theorem signed_variance_sharp (he : Even n) (hn : 128 ≤ n) (s : Fin n → Bool)
    {B : ℝ} (hb : 0.256 ≤ B) (hloss : (n : ℝ) ^ 2 * (B - Box.score s) ≤ 50) :
    (∑ k, centeredHat (Box.T (Box.field s)) k ^ 2) ≤ 0.153 ^ 2 := by
  have hn' : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have hmin : 0.25294 ≤ Box.score s := by
    by_contra! h
    have h₁ : 0.00306 ≤ B - Box.score s := by linarith
    have h₂ := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 128) hn' 2) h₁
      (by norm_num) (sq_nonneg (n : ℝ))
    linarith only [hloss, h₂]
  rw [centered_sq]
  obtain ⟨hu, hl⟩ := signed_moments he hn s
  linarith only [hu, hl, hmin, sq_nonneg
    (mean (fun i => |Box.T (Box.field s) i|) - 0.322)]

theorem signed_slope (he : Even n) (hn : 128 ≤ n) (s : Fin n → Bool) (θ : Fin n → ℝ)
    (hS : 0 ≤ S) (hθ : energy (realList (grid θ)) ≤ S ^ 2) (sharp : Bool)
    {B : ℝ} (hb : 0.256 ≤ B)
    (hloss : sharp = true → (n : ℝ) ^ 2 * (B - Box.score s) ≤ 50) :
    mean (fun i => |Box.T (Box.field s) i| * omegaField θ i) ≤
      (if sharp then 2.46 else 2.80) * S / n := by
  have hd : differenceMass (Box.T (Box.field s)) ≤ (4.936 * (n : ℝ)⁻¹) ^ 2 := by
    refine (difference_T he _).trans ?_
    rw [mean_field_sq, ← mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (by positivity) (Box.amplitude_pos (by omega)).le)
    rw [div_eq_mul_inv, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hp := mul_le_mul Real.pi_lt_d4.le (amplitude_bounds_128 hn).2
      (Box.amplitude_pos (by omega : 2 ≤ n)).le (by norm_num)
    exact hp.trans (by norm_num)
  apply slope_of_mass _ _ (by split <;> norm_num) hS hθ
  split
  · rename_i ht
    have hm := angular_mass_cs _ (by norm_num : (0 : ℝ) ≤ 0.153) (by positivity)
      (signed_variance_sharp he hn s hb (hloss ht)) hd
    linarith only [hm, (by positivity : 0 ≤ (n : ℝ)⁻¹)]
  · have hm := angular_mass_cs _ (by norm_num : (0 : ℝ) ≤ 0.198) (by positivity)
      (signed_variance he hn s) hd
    linarith only [hm, (by positivity : 0 ≤ (n : ℝ)⁻¹)]

end Erdos1045.Tail
