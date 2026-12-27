module

public import Diameter.WordModulus
public import Diameter.TailMean

/-!
# Angular variation estimate for the potential

Both constants enter through finite sums or pointwise inequalities.
The estimate is uniform and does not require a sign pattern for the input.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Word.Sine

open Finset Spectral Tail

variable {n : ℕ} [NeZero n] {C : ℝ}

def degree (k : ZMod n) : ℝ := (k.val : ℝ) * (n - (k.val : ℝ))

def pairing (t g : ZMod n → ℝ) : ℝ :=
  ∑ k : ZMod n, sine n k.val * ‖hat (realList t) k‖ * ‖hat (realList (fluctuation g)) k‖

theorem degree_nonneg (k : ZMod n) : 0 ≤ degree k :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast k.val_lt.le))

theorem degree_pos {k : ZMod n} (h : k ≠ 0) : 0 < degree k := by
  have h₁ : 0 < k.val :=
    Nat.pos_of_ne_zero (fun hv => h (by rw [← ZMod.natCast_zmod_val k, hv, Nat.cast_zero]))
  exact mul_pos (by positivity) (sub_pos.mpr (by exact_mod_cast k.val_lt))

theorem degree_mul_weight (k : ZMod n) : degree k * weight k = sine n k.val ^ 2 := by
  by_cases hk : k = 0
  · simp [hk, sine]
  exact mul_div_cancel₀ _ (degree_pos hk).ne'

theorem energy_nonneg (f : ZMod n → ℝ) : 0 ≤ energy (realList f) := by
  rw [energy]
  positivity

theorem pairing_sq (hn : 2 ≤ n) (t g : ZMod n → ℝ) :
    (n : ℝ) / 2 * pairing t g ^ 2 ≤ energy (realList t) * powerSum g := by
  let T (k : ZMod n) := ‖hat (realList t) k‖
  let H (k : ZMod n) := ‖hat (realList (fluctuation g)) k‖
  have hp (k : ZMod n) (_ : k ∈ univ) : (sine n k.val * T k * H k) ^ 2 ≤
      degree k * T k ^ 2 * (weight k * H k ^ 2) := by
    rw [mul_pow, mul_pow, ← degree_mul_weight]
    exact le_of_eq (by ring)
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun k _ => mul_nonneg (degree_nonneg k) (sq_nonneg (T k)))
    (fun k _ => mul_nonneg (weight_nonneg k) (sq_nonneg (H k))) hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (modulus_contraction hn g) (energy_nonneg t))
  rw [energy_eq_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcs (by positivity)

theorem potential_power (he : Even n) (hC : 0 ≤ C)
    (hc : ∀ k : ZMod n, 4 * (n : ℝ) ^ 3 * sine n k.val ^ 2 * Box.gamma n k.val ≤
      C * ((k.val : ℝ) * (n - (k.val : ℝ)))) (f : Fin n → ℝ) :
    4 * (n : ℝ) ^ 3 * powerSum (grid (Box.T f)) ≤ C * (2 * Box.V f) := by
  rw [powerSum, V_fourier, mul_sum, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [norm_hat_T he]
  have hb : 4 * (n : ℝ) ^ 3 * weight k * Box.gamma n k.val ≤ C := by
    by_cases hk : k = 0
    · rw [hk, weight_zero, mul_zero, zero_mul]
      exact hC
    apply le_of_mul_le_mul_right _ (degree_pos hk)
    calc
      _ = 4 * (n : ℝ) ^ 3 * (degree k * weight k) * Box.gamma n k.val := by ring
      _ ≤ _ := by rw [degree_mul_weight]; exact hc k
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hb
    (mul_nonneg (Box.gamma_nonneg _ _) (sq_nonneg (‖hat (realList (grid f)) k‖))))
  ring

theorem angular_estimate (hn : 2 ≤ n) (he : Even n) (hC : 0 ≤ C)
    (hc : ∀ k : ZMod n, 4 * (n : ℝ) ^ 3 * sine n k.val ^ 2 * Box.gamma n k.val ≤
      C * ((k.val : ℝ) * (n - (k.val : ℝ)))) (t : ZMod n → ℝ) (f : Fin n → ℝ) :
    |∑ i, |grid (Box.T f) i| * forward t i| / 2 ≤
      Real.sqrt (Box.V f) * (Real.sqrt C * Real.sqrt (energy (realList t)) / n) := by
  let g := grid (Box.T f)
  have hpair : |∑ i, |g i| * forward t i| / 2 ≤ (n : ℝ) * pairing t g := by
    rw [div_le_iff₀ zero_lt_two]
    refine (spectral_pairing t g).trans_eq ?_
    unfold pairing
    ring
  have en := energy_nonneg t
  have vf := Box.V_nonneg f
  have hs : ((n : ℝ) ^ 2 * pairing t g) ^ 2 ≤ Box.V f * (C * energy (realList t)) := by
    calc
      _ = (2 * (n : ℝ) ^ 3) * ((n : ℝ) / 2 * pairing t g ^ 2) := by ring
      _ ≤ 2 * (n : ℝ) ^ 3 * (energy (realList t) * powerSum g) :=
        mul_le_mul_of_nonneg_left (pairing_sq hn t g) (by positivity)
      _ = energy (realList t) / 2 * (4 * (n : ℝ) ^ 3 * powerSum g) := by ring
      _ ≤ energy (realList t) / 2 * (C * (2 * Box.V f)) :=
        mul_le_mul_of_nonneg_left (potential_power he hC hc f) (by positivity)
      _ = _ := by ring
  apply hpair.trans
  rw [← mul_div_assoc, le_div_iff₀ (by positivity),
    show (n : ℝ) * pairing t g * n = (n : ℝ) ^ 2 * pairing t g by ring]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (Real.sqrt (Box.V f)), mul_pow (Real.sqrt C), Real.sq_sqrt vf, Real.sq_sqrt hC, Real.sq_sqrt en]
  exact hs

end Erdos1045.Word.Sine
