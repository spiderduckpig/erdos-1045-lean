module

public import Diameter.Defs
public import Diameter.TailSplit
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {n m : ℕ} [NeZero n] {q : Fin n → ℝ} {v : ZMod n → ℂ} {Q : ℝ}

def Free (v : ZMod n → ℂ) (m : ℕ) : Prop :=
  (∀ i, v (i + m) = v i) ∧ (∀ i, edgeImag v i = 0)

theorem first_add (q r : Fin n → ℝ) : first (q + r) = first q + first r := by
  simp only [first, Pi.add_apply, Complex.ofReal_add, mul_add, sum_add_distrib]

theorem first_scale (a : ℝ) (q : Fin n → ℝ) : first (a • q) = (a : ℂ) * first q := by
  simp only [first, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  simp_rw [mul_left_comm _ (a : ℂ), ← mul_sum]
  rw [mul_left_comm]

def Jlin (n : ℕ) [NeZero n] : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun q i := 2 * (first q * w (ZMod.finEquiv n i)).im
  map_add' q r := by
    funext i
    simp only [first_add, add_mul, Complex.add_im, mul_add, Pi.add_apply]
  map_smul' a q := by
    funext i
    simp only [first_scale, mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

def J (n : ℕ) [NeZero n] : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap (Jlin n)

theorem J_apply (q : Fin n → ℝ) (i : Fin n) :
    J n q i = 2 * (first q * w (ZMod.finEquiv n i)).im := rfl

theorem grid_J (q : Fin n → ℝ) : grid (J n q) = EvenTrial.transverse (grid q) := by
  funext i
  rw [grid, J_apply, first_eq_hat, RingEquiv.apply_symm_apply]
  rfl

theorem J_square (hn : 3 ≤ n) (q : Fin n → ℝ) :
    mean (fun i => J n q i ^ 2) = 2 * ‖first q‖ ^ 2 := by
  have hne : (1 : ZMod n) ≠ -1 := by
    intro e
    have he := congrArg ZMod.val e
    rw [EvenTrial.one_val (by omega), EvenTrial.neg_one_val (by omega)] at he
    omega
  rw [mean_sq, grid_J, first_band_sum hn, first_eq_hat]
  · unfold realList
    rw [EvenTrial.transverse_hat, EvenTrial.transverse_hat, ite_eq_left rfl, ite_eq_right hne,
      ite_eq_right (Ne.symm hne), ite_eq_left rfl, zero_add, add_zero, hat_real_neg,
      norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_conj, one_mul, two_mul]
  · intro k hk hk'
    unfold realList
    rw [EvenTrial.transverse_hat, ite_eq_right hk, ite_eq_right hk', add_zero, norm_zero,
      zero_pow (by decide : 2 ≠ 0)]

theorem first_lower (hn : 3 ≤ n) (q : Fin n → ℝ) :
    2 * ‖first q‖ ^ 2 ≤ mean (fun i => q i ^ 2) := by
  have hne : (1 : ZMod n) ≠ -1 := by
    intro e
    have he := congrArg ZMod.val e
    rw [EvenTrial.one_val (by omega), EvenTrial.neg_one_val (by omega)] at he
    omega
  rw [first_eq_hat, mean_sq]
  have h := sum_le_sum_of_subset_of_nonneg (f := fun k => ‖hat (realList (grid q)) k‖ ^ 2)
    (show ({1,-1} : Finset (ZMod n)) ⊆ univ from subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [sum_pair hne, realList_neg, Complex.norm_conj, ← two_mul] at h
  exact h

theorem J_rms (hn : 3 ≤ n) (hq : Frozen.RMS q Q) : Frozen.RMS (J n q) Q :=
  ⟨hq.pos, (J_square hn q).trans_le ((first_lower hn q).trans hq.sq)⟩

theorem J_rms_sup (hn : 3 ≤ n) (hq : Frozen.RMS q Q) (i : Fin n) : |J n q i| ≤ √2 * Q := by
  have h := EvenTrial.transverse_le (grid q) (ZMod.finEquiv n i)
  change |EvenTrial.transverse (grid q) _| ≤ 2 * ‖hat (realList (grid q)) 1‖ at h
  rw [← grid_J, grid_apply, ← first_eq_hat] at h
  refine h.trans ?_
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hq.pos)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [first_lower hn q, hq.sq]

theorem J_rms_sup' (hn : 3 ≤ n) (hq : Frozen.RMS q Q) (i : Fin n) : |J n q i| ≤ 1.415 * Q :=
  (J_rms_sup hn hq i).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) hq.pos)

theorem first_sup_norm (q : Fin n → ℝ) : ‖first q‖ ≤ ‖q‖ := by
  rw [first, norm_mul, Complex.ofReal_inv, Complex.ofReal_natCast, norm_inv,
    Complex.norm_natCast, ← div_eq_inv_mul,
    div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n) : 0 < (n : ℝ))]
  refine (norm_sum_le _ _).trans ?_
  have hs := sum_le_sum (s := univ) fun i _ => norm_le_pi_norm q i
  simp only [norm_mul, norm_phase, one_mul, Complex.norm_real]
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hs

theorem J_norm (q : Fin n → ℝ) : ‖J n q‖ ≤ 2 * ‖q‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [J_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans ?_) (by norm_num)
  rw [norm_mul, norm_w, mul_one]
  exact first_sup_norm q

theorem J_sup (n : ℕ) [NeZero n] : ‖J n‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) J_norm

theorem J_shift (hm : n = 2*m) (q : Fin n → ℝ) (i : ZMod n) :
    grid (J n q) (i+m) = -grid (J n q) i := by
  rw [grid_J, EvenTrial.transverse_shift _ hm]

theorem J_interior (q : Fin n → ℝ) (l : ZMod n) (hl : 2 ≤ l.val) (hu : l.val + 2 ≤ n) :
    hat (realList (grid (J n q))) l = 0 := by
  rw [grid_J]
  exact EvenTrial.transverse_interior _ l hl hu

end Erdos1045.Tail
