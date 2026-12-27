module

public import Diameter.FourierRows

/-!
# Opposite-chord and center energies

Only even harmonics contribute to opposite chords. The center coordinate is
the odd part of the imaginary edge field with the normalization of the
increment formula.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral

open Finset Perimeter OddCase
open scoped ComplexConjugate Real

variable {n h : ℕ} [NeZero n] {z : Fin n → ℂ}

/-- A nonconstant coefficient of an upper-bounded real field is controlled
by the deficit of its mean. -/
theorem norm_reHat_le {f : ZMod n → ℂ} (hf : ∀ i, (f i).re ≤ 1) {l : ZMod n} (hl : l ≠ 0) :
    ‖reHat f l‖ ≤ (n : ℝ)⁻¹ * ∑ i, (1 - (f i).re) := by
  have he : hat (fun i ↦ 1 - ((f i).re : ℂ)) l = -reHat f l := by
    rw [hat_sub, hat_const_zero 1 hl, zero_sub, reHat]
  rw [← norm_neg, ← he, hat_apply, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_w, one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hf i))]

theorem angle_half_turn (he : Even n) : angle n (n/2) = π/2 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hm : 2 * ((n/2:ℕ):ℝ) = n := by
    exact_mod_cast (show 2 * (n/2) = n by obtain ⟨k,hk⟩ := he; omega)
  rw [angle]
  field_simp
  linarith

theorem opposite_real (hn : 4 ≤ n) (he : Even n) (hf : Feasible z) (hh : h ∈ layers n) :
    rowX z h (n/2) ≤ Cone.deficit z ^ 2 / (n : ℝ)^2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hm : n/2 ∈ layers n := mem_layers.mpr ⟨by omega, le_rfl⟩
  have huv (i : ZMod n) : (chord (cyclic z) ((n/2:ℕ):ZMod n) i).re ≤ 1 := by
    obtain ⟨i,rfl⟩ := (ZMod.finEquiv n).surjective i
    rw [chord_cyclic]
    apply (Complex.re_le_norm _).trans
    rw [Cone.norm_ratio z hm, X, angle_half_turn he, Real.sin_pi_div_two,
      mul_one, mul_one, div_le_iff₀ (by norm_num), one_mul]
    exact hf _ _
  obtain ⟨hh₀,hh₁⟩ := mem_layers.mp hh
  have hu := norm_reHat_le huv (cast_ne_zero_of_pos_lt hh₀ (by omega : h < n))
  rw [← sum_ratio_cyclic z (n/2) (fun v ↦ 1 - v.re), sum_sub_distrib,
    ← Complex.re_sum, Cone.mean_ratio z hm, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hu
  rw [(rows_eq hn z hh hm).1, Cone.deficit_eq]
  have hw : weight n h ≤ 1 := by unfold weight; split <;> norm_num
  refine (mul_le_mul (mul_le_of_le_one_right (sq_nonneg (n : ℝ)) hw)
    (pow_le_pow_left₀ (norm_nonneg _) hu 2) (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
  field_simp

def oppositeT (z : Fin n → ℂ) (i : ZMod n) : ℝ :=
  (chord (cyclic z) ((n/2:ℕ):ZMod n) i).im

def centerQ (z : Fin n → ℂ) (i : ZMod n) : ℝ :=
  -(n : ℝ)/2 * ((chord (cyclic z) 1 i).im -
    (chord (cyclic z) 1 (i + ((n/2:ℕ):ZMod n))).im)

theorem w_half_turn (he : Even n) : w ((n/2:ℕ):ZMod n) = -1 := by
  have hm : 2 * (n/2) = n := by obtain ⟨k,hk⟩ := he; omega
  rw [w_natCast, ← phase_add, ← two_mul, hm, phase_self]

theorem t_odd_zero (he : Even n) (z : Fin n → ℂ) (hh : Odd h) :
    hat (fun i ↦ (oppositeT z i : ℂ)) h = 0 := by
  have hm : -((n/2:ℕ):ZMod n) = ((n/2:ℕ):ZMod n) := by
    apply neg_eq_of_add_eq_zero_left
    rw [← Nat.cast_add, show n/2+n/2=n by obtain ⟨k,hk⟩ := he; omega, ZMod.natCast_self]
  have ht : (fun i ↦ (oppositeT z (i + ((n/2:ℕ):ZMod n)) : ℂ)) =
      fun i ↦ (oppositeT z i : ℂ) := by
    funext i
    have hv := chord_reverse (cyclic z) ((n/2:ℕ):ZMod n) i
    rw [hm] at hv
    rw [oppositeT, oppositeT, hv]
  have hi := hat_translate (fun i ↦ (oppositeT z i : ℂ)) ((n/2:ℕ):ZMod n) h
  rw [ht, w_mul_nat, w_half_turn he, hh.neg_one_pow, neg_one_mul] at hi
  exact neg_eq_self.mp hi.symm

theorem centerQ_hat (he : Even n) (z : Fin n → ℂ) (h : ℕ) :
    hat (fun i ↦ (centerQ z i : ℂ)) h =
      if Odd h then -(n:ℂ) * edgeY z h else 0 := by
  unfold centerQ edgeY imHat
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, hat_const_mul, hat_sub]
  rw [hat_translate (fun i ↦ ((chord (cyclic z) 1 i).im : ℂ)), w_mul_nat, w_half_turn he]
  split
  next hh => rw [hh.neg_one_pow]; ring
  next hh => rw [(Nat.not_odd_iff_even.mp hh).neg_one_pow]; ring


theorem sum_weighted_hat (f : ZMod n → ℝ) (a : ℕ → ℝ) (h₀ : a 0 = 0)
    (hr : ∀ j ≤ n, a (n-j) = a j) :
    ∑ l : ZMod n, a l.val * ‖hat (fun i ↦ (f i : ℂ)) l‖^2 =
      2 * ∑ h ∈ layers n, weight n h * (a h * ‖hat (fun i ↦ (f i : ℂ)) h‖^2) := by
  have he (l : ZMod n) : a (-l).val * ‖hat (fun i ↦ (f i : ℂ)) (-l)‖^2 =
      a l.val * ‖hat (fun i ↦ (f i : ℂ)) l‖^2 := by
    by_cases h : l = 0
    · simp [h]
    rw [neg_val h, hr _ l.val_lt.le, hat_real_neg, RCLike.norm_conj]
  rw [sum_cyclic_layers (fun l : ZMod n ↦ a l.val * ‖hat (fun i ↦ (f i : ℂ)) l‖^2) he,
    ZMod.val_zero, h₀, zero_mul, zero_add]
  congr 1
  refine sum_congr rfl fun h hh ↦ ?_
  have := (mem_layers.mp hh).1
  have := (mem_layers.mp hh).2
  rw [ZMod.val_natCast_of_lt (by omega : h < n)]

theorem real_energy_layers (f : ZMod n → ℝ) :
    energy (fun i ↦ (f i : ℂ)) =
      (n : ℝ) * ∑ h ∈ layers n, weight n h *
        ((h : ℝ) * (n-h) * ‖hat (fun i ↦ (f i : ℂ)) h‖^2) := by
  have hr (j : ℕ) (hj : j ≤ n) :
      ((n-j : ℕ):ℝ) * (n-((n-j : ℕ):ℝ)) = (j : ℝ) * (n-j) := by
    rw [Nat.cast_sub hj]
    ring
  rw [energy_eq_sum, sum_weighted_hat f (fun h ↦ (h:ℝ) * (n-h)) (by simp) hr]
  ring

theorem opposite_t (hn : 4 ≤ n) (he : Even n) (z : Fin n → ℂ) :
    energy (fun i ↦ (oppositeT z i : ℂ)) =
      ∑ h ∈ (layers n).filter Even, (h : ℝ) * (n-h) / n * rowI z h (n/2) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hm : n/2 ∈ layers n := mem_layers.mpr ⟨by omega, le_rfl⟩
  rw [real_energy_layers, Finset.mul_sum, sum_filter]
  refine sum_congr rfl fun h hh ↦ ?_
  split
  next =>
    rw [(rows_eq hn z hh hm).2]
    unfold imHat oppositeT
    field_simp
  next ho =>
    rw [t_odd_zero he z (Nat.not_even_iff_odd.mp ho)]
    simp

theorem opposite_q (_hn : 4 ≤ n) (he : Even n) (z : Fin n → ℂ) :
    V (centerQ z) = ∑ h ∈ (layers n).filter Odd, g n h * covY z h := by
  rw [V, sum_weighted_hat (centerQ z) (g n) (g_zero n) (fun _ hj ↦ g_reflect hj),
    mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0), sum_filter]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [centerQ_hat he]
  split
  · rw [norm_mul, norm_neg, Complex.norm_natCast, covY]
    ring
  · simp

end Erdos1045.Spectral
