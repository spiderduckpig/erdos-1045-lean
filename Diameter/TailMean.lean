module

public import Diameter.Defs
public import Diameter.TailSquareSum
public import Diameter.BoxFourier
public import Diameter.BoxWord

/-!
# Normalized means, energy, and operator estimates on actual fields
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Tail

open Finset Spectral

variable {n : ℕ}

/-- Normalized mean on a full-period list. -/
def mean (f : Fin n → ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i, f i

theorem mean_le {f g : Fin n → ℝ} (h : ∀ i, f i ≤ g i) : mean f ≤ mean g :=
  mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => h i)) (by positivity)

theorem mean_add (f g : Fin n → ℝ) :
    mean (fun i => f i + g i) = mean f + mean g := by simp only [mean, sum_add_distrib, mul_add]

theorem mean_sub (f g : Fin n → ℝ) :
    mean (fun i => f i - g i) = mean f - mean g := by simp only [mean, sum_sub_distrib, mul_sub]

theorem mean_mul (c : ℝ) (f : Fin n → ℝ) :
    mean (fun i => c * f i) = c * mean f := by rw [mean, mean, ← mul_sum, mul_left_comm]

variable [NeZero n]

def omegaField (θ : Fin n → ℝ) (i : Fin n) : ℝ :=
  (n : ℝ) / 2 * (θ (i + 1) - θ i)

theorem mean_const (c : ℝ) : mean (fun _ : Fin n => c) = c := by
  rw [mean, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    inv_mul_cancel_left₀ (NeZero.ne (n : ℝ))]

theorem mean_field_sq (s : Fin n → Bool) :
    mean (fun i => Box.field s i ^ 2) = Box.amplitude n ^ 2 := by
  rw [← mean_const (n := n) (Box.amplitude n ^ 2)]
  congr 1
  funext i
  rcases Box.field_sign s i with h | h <;> simp [h]

theorem mean_T (f g : Fin n → ℝ) :
    mean (fun i => f i * Box.T g i) = 2 * Box.pair (Box.matrix n) f g := by
  rw [mean, Box.pair, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Box.T]
  have hn := NeZero.ne (n : ℝ)
  field_simp

theorem mean_self_T (f : Fin n → ℝ) :
    mean (fun i => f i * Box.T f i) = 2 * Box.V f := by
  rw [mean_T, Box.pair_self, Box.V]

theorem mean_sq (f : Fin n → ℝ) :
    mean (fun i => f i ^ 2) = ∑ k, ‖hat (realList (grid f)) k‖ ^ 2 := by
  rw [real_parseval, mean, ← sum_grid]
  rfl

theorem V_fourier (f : Fin n → ℝ) :
    2 * Box.V f = ∑ k : ZMod n, Box.gamma n k.val * ‖hat (realList (grid f)) k‖ ^ 2 := by
  rw [Box.V_eq_sum, mul_sum]
  refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun i => ?_
  change _ = Box.gamma n (ZMod.finEquiv n i).val *
    ‖hat (realList (grid f)) (ZMod.finEquiv n i)‖ ^ 2
  rw [finEquiv_val, ← finEquiv_cast, Box.power_eq_coeff]
  change 2 * (Box.gamma n i.val / 2 * ‖Box.coeff f i.val‖ ^ 2) =
    Box.gamma n i.val * ‖Box.coeff f i.val‖ ^ 2
  ring

theorem norm_hat_T (he : Even n) (f : Fin n → ℝ) (k : ZMod n) :
    ‖hat (realList (grid (Box.T f))) k‖ =
      Box.gamma n k.val * ‖hat (realList (grid f)) k‖ := by
  rw [hat_T he, norm_mul, Complex.norm_of_nonneg (Box.gamma_nonneg _ _)]

theorem V_bound (he : Even n) (hn : 128 ≤ n) (f : Fin n → ℝ) :
    Box.V f ≤ 0.251 / 2 * mean (fun i => f i ^ 2) := by
  have hu : 2 * Box.V f ≤ 0.251 * mean (fun i => f i ^ 2) := by
    rw [V_fourier, mean_sq, mul_sum]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (gamma_bound he hn k.val)
      (sq_nonneg _)
  linarith only [hu]

theorem mean_T_sq (he : Even n) (hn : 128 ≤ n) (f : Fin n → ℝ) :
    mean (fun i => Box.T f i ^ 2) ≤ 0.251 * (2 * Box.V f) := by
  rw [mean_sq, V_fourier, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [norm_hat_T he, mul_pow, ← mul_assoc]
  rw [sq (Box.gamma n k.val)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (gamma_bound he hn k.val) (Box.gamma_nonneg _ _))
    (sq_nonneg _)

theorem T_sup_of_sum (he : Even n) (f : Fin n → ℝ) {C Q : ℝ} (hC : 0 ≤ C)
    (hQ : 0 ≤ Q) (hb : (∑ k : ZMod n, Box.gamma n k.val ^ 2) ≤ C ^ 2)
    (hf : mean (fun i => f i ^ 2) ≤ Q ^ 2) (i : Fin n) :
    |Box.T f i| ≤ C * Q := by
  have hin := inversion (realList (grid (Box.T f))) (ZMod.finEquiv n i)
  rw [realList, grid_apply] at hin
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hin]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_w, mul_one, norm_hat_T he]
  apply le_of_sq_le_sq _ (mul_nonneg hC hQ)
  rw [mul_pow]
  rw [mean_sq] at hf
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul hb hf (by positivity) (sq_nonneg _))

/-- Removing both first frequencies gives the improved energy price for a real field. -/
theorem V_harmonic (he : Even n) (hn : 128 ≤ n) (f : Fin n → ℝ) :
    Box.V f ≤ 0.251 / 2 * (mean (fun i => f i ^ 2) - 2 * ‖first f‖ ^ 2) := by
  let F := realList (grid f)
  let W (k : ZMod n) := (0.251 - Box.gamma n k.val) * ‖hat F k‖ ^ 2
  have h₁ : (1 : ZMod n).val = 1 := by
    simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (show 1 < n by omega)
  have hne : (1 : ZMod n) ≠ -1 := by
    have h : (1 : ZMod n) ≠ 0 := by
      intro hz
      rw [hz, ZMod.val_zero] at h₁
      omega
    let : NeZero (1 : ZMod n) := ⟨h⟩
    intro h'
    have hu := congrArg ZMod.val h'
    rw [ZMod.val_neg_of_ne_zero (1 : ZMod n), h₁] at hu
    omega
  have hsmall : W 1 + W (-1) ≤ ∑ k, W k := by
    have hsub : ({1, -1} : Finset (ZMod n)) ⊆ univ := subset_univ _
    have hW (k : ZMod n) : 0 ≤ W k :=
      mul_nonneg (sub_nonneg.mpr (gamma_bound he hn _)) (sq_nonneg _)
    have hx := sum_le_sum_of_subset_of_nonneg (f := W) hsub (fun k _ _ => hW k)
    rwa [sum_pair hne] at hx
  have hzero : Box.gamma n 1 = 0 := by
    rw [Box.gamma, ite_eq_right (by simp [Box.active])]
  have hneg : ‖hat F (-1)‖ = ‖hat F 1‖ := by
    have hh : hat F (-1) = starRingEnd ℂ (hat F 1) := hat_real_neg _ _
    rw [hh, RCLike.norm_conj]
  have hall : (∑ k, W k) =
      0.251 * mean (fun i => f i ^ 2) - 2 * Box.V f := by
    rw [mean_sq, V_fourier, Finset.mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sub_mul _ _ _
  rw [hall] at hsmall
  unfold W at hsmall
  rw [gamma_neg he (1 : ZMod n), h₁, hzero, hneg] at hsmall
  rw [first_eq_hat]
  unfold F at hsmall
  linarith only [hsmall]

variable {m : ℕ} [NeZero m]

theorem T_sup (hn : 128 ≤ 2 * m) (f : Fin (2 * m) → ℝ) {Q : ℝ} (hQ : 0 ≤ Q)
    (hf : mean (fun i => f i ^ 2) ≤ Q ^ 2) (i : Fin (2 * m)) :
    |Box.T f i| ≤ 0.63 * Q :=
  T_sup_of_sum (even_two_mul m) f (by norm_num) hQ (gamma_sum_128 hn) hf i

theorem T_sup_tail (hn : 10000 ≤ 2 * m) (f : Fin (2 * m) → ℝ) {Q : ℝ} (hQ : 0 ≤ Q)
    (hf : mean (fun i => f i ^ 2) ≤ Q ^ 2) (i : Fin (2 * m)) :
    |Box.T f i| ≤ 0.58 * Q :=
  T_sup_of_sum (even_two_mul m) f (by norm_num) hQ (gamma_sum_10000 hn) hf i

end Erdos1045.Tail
