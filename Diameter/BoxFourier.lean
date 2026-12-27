module

public import Diameter.Defs
public import Diameter.BoxSpectral
public import Diameter.Word
public import Diameter.FourierSpectrum
import Diameter.BuildAfterFiltersFast

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Finset Real
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]

def cyclic (f : Fin n → ℝ) (i : ZMod n) : ℝ := f ((ZMod.finEquiv n).symm i)

def coeff (f : Fin n → ℝ) (l : ℕ) : ℂ :=
  Spectral.hat (fun j => (cyclic f j : ℂ)) (l : ZMod n)

theorem toZ_val (i : Fin n) : (ZMod.finEquiv n i).val = i.val := by
  cases n with
  | zero => exact i.elim0
  | succ n => rfl

theorem toZ (i : Fin n) : ZMod.finEquiv n i = (i.val : ZMod n) := by
  rw [← toZ_val i, ZMod.natCast_zmod_val]

theorem wave_exp (i : Fin n) (l : ℕ) :
    Spectral.w (ZMod.finEquiv n i * (l : ZMod n)) =
    Complex.exp ((wave n l i.val : ℂ) * Complex.I) := by
  rw [toZ, ← Nat.cast_mul, Spectral.w_natCast, Spectral.phase, ← Complex.exp_add]
  congr 1
  unfold wave angle
  push_cast
  ring

theorem coeff_apply (f : Fin n → ℝ) (l : ℕ) :
    coeff f l = (n : ℂ)⁻¹ * ∑ i, conj (Complex.exp ((wave n l i.val : ℂ) * Complex.I)) *
      (f i : ℂ) := by
  rw [coeff, Spectral.hat_apply, ← Equiv.sum_comp (ZMod.finEquiv n).toEquiv]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change Spectral.w (-(ZMod.finEquiv n i * (l : ZMod n))) *
    (cyclic f (ZMod.finEquiv n i) : ℂ) = _
  rw [← Spectral.conj_w, wave_exp]
  simp [cyclic]

theorem power_eq_coeff (f : Fin n → ℝ) (l : ℕ) : power f l = ‖coeff f l‖ ^ 2 := by
  rw [coeff_apply, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, Complex.sq_norm,
    Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, mul_zero, sub_zero, zero_add, neg_mul, sum_neg_distrib]
  unfold power
  ring

theorem power_shift (f : Fin n → ℝ) (t : Fin n) (l : ℕ) :
    power (fun i => f (i + t)) l = power f l := by
  rw [power_eq_coeff, power_eq_coeff]
  have h : (fun j : ZMod n => (cyclic (fun i => f (i + t)) j : ℂ)) =
      fun j : ZMod n => (cyclic f (j + ZMod.finEquiv n t) : ℂ) := by
    funext j
    simp [cyclic]
  rw [coeff, h, Spectral.hat_translate (fun j => (cyclic f j : ℂ)) (ZMod.finEquiv n t), norm_mul, Spectral.norm_w, one_mul]
  rfl

theorem power_sum (f : Fin n → ℝ) :
    (n : ℝ) * ∑ l : Fin n, power f l.val = ∑ i, f i ^ 2 := by
  have h := Spectral.parseval (fun j => (cyclic f j : ℂ))
  rw [← Equiv.sum_comp (ZMod.finEquiv n).toEquiv,
    ← Equiv.sum_comp (ZMod.finEquiv n).toEquiv
      (fun l => ‖Spectral.hat (fun j => (cyclic f j : ℂ)) l‖ ^ 2)] at h
  simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, cyclic,
    RingEquiv.symm_apply_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  simp only [power_eq_coeff, coeff, ← toZ]
  exact h.symm

theorem power_sum_sign {f : Fin n → ℝ} {A : ℝ} (hf : IsSign A f) :
    ∑ l : Fin n, power f l.val = A ^ 2 := by
  have h : ∀ i, f i ^ 2 = A ^ 2 := by
    intro i
    rcases hf i with h | h <;> simp [h]
  apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 from NeZero.ne _)
  rw [power_sum]
  simp [h]

variable {m : ℕ} [NeZero m]

theorem coeff_even {f : Fin (2 * m) → ℝ} (hf : ∀ i, f (i + Word.half m) = -f i)
    {l : ℕ} (hl : Even l) : coeff f l = 0 := by
  let F : ZMod (2 * m) → ℂ := fun j => (cyclic f j : ℂ)
  have he : ZMod.finEquiv (2 * m) (Word.half m) * (l : ZMod (2 * m)) = 0 := by
    obtain ⟨k, rfl⟩ := hl
    rw [toZ, Word.val_half, ← Nat.cast_mul,
      show m * (k + k) = 2 * m * k by ring, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have ht := Spectral.hat_translate F (ZMod.finEquiv (2 * m) (Word.half m)) (l : ZMod (2 * m))
  have hF : (fun j => F (j + ZMod.finEquiv (2 * m) (Word.half m))) =
      fun j => (-1 : ℂ) * F j := by
    funext j
    simp [F, cyclic, hf]
  rw [he, Spectral.w_zero, one_mul, hF, Spectral.hat_const_mul, neg_one_mul] at ht
  exact neg_eq_self.mp ht

theorem power_even {f : Fin (2 * m) → ℝ} (hf : ∀ i, f (i + Word.half m) = -f i)
    {l : ℕ} (hl : Even l) : power f l = 0 := by
  rw [power_eq_coeff, coeff_even hf hl, norm_zero]
  norm_num

omit [NeZero m] in
theorem gamma_eq_g {l : ℕ} (hl : Odd l) : gamma (2 * m) l = Spectral.g (2 * m) l := by
  by_cases h : active (2 * m) l
  · have h₁ : 2 ≤ l ∧ l + 2 ≤ 2 * m := by obtain ⟨_, _, _⟩ := h; omega
    rw [gamma, ite_eq_left h, Spectral.g, ite_eq_left h₁]
    simp only [Spectral.u, Spectral.sine, angle, Nat.cast_one, mul_one,
      div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring_nf
  · have h₁ : ¬ (2 ≤ l ∧ l + 2 ≤ 2 * m) := by
      intro h'
      apply h
      refine ⟨hl, ?_⟩
      obtain ⟨k, hk⟩ := hl
      omega
    simp [gamma, Spectral.g, h, h₁]

/-- Equality with the full spectral energy for antiperiodic real fields. -/
theorem V_eq_spectral {f : Fin (2 * m) → ℝ} (hf : ∀ i, f (i + Word.half m) = -f i) :
    V f = Spectral.V (cyclic f) := by
  rw [V_eq_sum, Spectral.V, ← Equiv.sum_comp (ZMod.finEquiv (2 * m)).toEquiv, sum_div]
  refine sum_congr rfl fun i _ => ?_
  change _ = Spectral.g (2 * m) (ZMod.finEquiv (2 * m) i).val *
      ‖Spectral.hat (fun j => (cyclic f j : ℂ)) (ZMod.finEquiv (2 * m) i)‖ ^ 2 / 2
  rw [toZ_val, toZ]
  change _ = Spectral.g (2 * m) i.val * ‖coeff f i.val‖ ^ 2 / 2
  rw [← power_eq_coeff]
  rcases Nat.even_or_odd i.val with he | ho
  · rw [power_even hf he]
    ring
  · rw [gamma_eq_g ho]
    ring

end Erdos1045.Box
