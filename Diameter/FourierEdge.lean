module

public import Diameter.Fourier
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Edge multipliers

The phase of a chord multiplier is kept explicit. In particular the product of
the two edge multipliers at opposite nonexceptional chord frequencies is
negative. This accounts for the change of origin to edge midpoints.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate Real

namespace Erdos1045.Spectral

def sine (n j : ℕ) : ℝ := Real.sin (π * j / n)

def phase (n j : ℕ) : ℂ := Complex.exp (((π * j / n : ℝ) : ℂ) * Complex.I)

/-- Regular edge length ratio of a k-step chord to a one-step chord. -/
def u (n k : ℕ) : ℝ := sine n k / sine n 1

theorem sine_pos {n j : ℕ} (hj : 0 < j) (hjn : j < n) : 0 < sine n j := by
  have h : 0 < n := hj.trans hjn
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ))]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hjn) Real.pi_pos

theorem u_pos {n j : ℕ} (hj : 0 < j) (hjn : j < n) : 0 < u n j :=
  div_pos (sine_pos hj hjn) (sine_pos (by decide) (by omega))

theorem phase_add (n j k : ℕ) : phase n (j + k) = phase n j * phase n k := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem norm_phase (n k : ℕ) : ‖phase n k‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_ne_zero (n k : ℕ) : phase n k ≠ 0 := Complex.exp_ne_zero _

theorem conj_phase (n k : ℕ) : conj (phase n k) = (phase n k)⁻¹ := by
  rw [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    Complex.exp_neg]

variable {n : ℕ} [NeZero n]

theorem sine_reflect {j : ℕ} (hj : j ≤ n) : sine n (n - j) = sine n j := by
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  unfold sine
  rw [Nat.cast_sub hj, show π * ((n : ℝ) - j) / n = π - π * j / n by field_simp,
    Real.sin_pi_sub]

theorem u_reflect {j : ℕ} (hj : j ≤ n) : u n (n - j) = u n j := by
  rw [u, u, sine_reflect hj]

@[simp] theorem phase_self (n : ℕ) [NeZero n] : phase n n = -1 := by
  rw [phase, mul_div_cancel_right₀ _ (NeZero.ne (n : ℝ)), Complex.exp_pi_mul_I]

theorem w_natCast (n : ℕ) [NeZero n] (j : ℕ) :
    w (j : ZMod n) = phase n j * phase n j := by
  rw [w, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem w_natCast_sub_one (n : ℕ) [NeZero n] (j : ℕ) :
    w (j : ZMod n) - 1 = 2 * (sine n j : ℂ) * Complex.I * phase n j := by
  rw [w_natCast, sine, Complex.ofReal_sin, Complex.two_sin, neg_mul, Complex.exp_neg,
    mul_assoc _ Complex.I Complex.I, Complex.I_mul_I]
  change phase n j * phase n j - 1 =
    ((phase n j)⁻¹ - phase n j) * -1 * phase n j
  have := phase_ne_zero n j
  field_simp
  ring

omit [NeZero n] in
theorem cast_ne_zero_of_pos_lt {a : ℕ} (ha : 0 < a) (han : a < n) :
    (a : ZMod n) ≠ 0 := by
  intro e
  have h := (ZMod.val_eq_zero _).mpr e
  rw [ZMod.val_natCast_of_lt han] at h
  omega

omit [NeZero n] in
theorem one_ne_zero_of_lt (hn : 1 < n) : (1 : ZMod n) ≠ 0 := by
  simpa only [Nat.cast_one] using cast_ne_zero_of_pos_lt (by decide : 0 < 1) hn

/-- Sine and phase of an arbitrary layer multiplier. -/
theorem D_phase {a : ℕ} (ha : 0 < a) (han : a < n) (l : ℕ) :
    D (l + 1) (a : ZMod n) =
      ((sine n (a * (l + 1)) / sine n a : ℝ) : ℂ) * phase n (a * l) := by
  have hs : (sine n a : ℂ) ≠ 0 := by exact_mod_cast (sine_pos ha han).ne'
  have hp := phase_ne_zero n a
  have hi := Complex.I_ne_zero
  rw [D_eq_div _ (cast_ne_zero_of_pos_lt ha han), ← Nat.cast_mul, w_natCast_sub_one,
    w_natCast_sub_one, Complex.ofReal_div,
    show phase n (a * (l + 1)) = phase n (a * l) * phase n a by
      rw [Nat.mul_add, Nat.mul_one, phase_add]]
  field_simp

theorem D_edge (hn : 1 < n) (l : ℕ) :
    D (l + 1) (1 : ZMod n) = (u n (l + 1) : ℂ) * phase n l := by
  simpa only [Nat.cast_one, Nat.one_mul, u] using D_phase (by decide : 0 < 1) hn l

theorem norm_D_edge {l : ℕ} (hl : l + 1 < n) :
    ‖D (l + 1) (1 : ZMod n)‖ = u n (l + 1) := by
  rw [D_edge (by omega), norm_mul, norm_phase, mul_one,
    Complex.norm_of_nonneg (u_pos (by omega) hl).le]

theorem D_edge_mul_opposite {l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) (hn : 1 < n) :
    D (l + 1) (1 : ZMod n) * D (n - l + 1) (1 : ZMod n) =
      -((u n (l + 1) * u n (l - 1) : ℝ) : ℂ) := by
  rw [D_edge hn, D_edge hn, mul_mul_mul_comm, ← phase_add, Nat.add_sub_of_le hln,
    phase_self, show n - l + 1 = n - (l - 1) by omega,
    u_reflect (by omega), Complex.ofReal_mul, mul_neg_one]

omit [NeZero n] in
theorem val_add_one {l : ZMod n} (hl : l.val + 1 < n) : (l + 1).val = l.val + 1 := by
  have h1 : (1 : ZMod n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  rw [ZMod.val_add_of_lt (by omega), h1]

theorem val_neg_add_one {l : ZMod n} (hl : 2 ≤ l.val) :
    (-l + 1).val = n - l.val + 1 := by
  have h0 : NeZero l := ⟨fun e ↦ by rw [(ZMod.val_eq_zero _).mpr e] at hl; omega⟩
  have he := ZMod.val_neg_of_ne_zero l
  have := l.val_lt
  rw [val_add_one (by omega), he]

theorem hat_edge (z : ZMod n → ℂ) {l : ZMod n} (hl : l.val + 1 < n) :
    hat (chord z 1) l = hat z (l + 1) * ((u n (l.val + 1) : ℂ) * phase n l.val) := by
  rw [hat_chord z (one_ne_zero_of_lt (by omega)), val_add_one hl, D_edge (by omega)]

/-- Real component of a complex field, Fourier transformed. -/
def reHat (f : ZMod n → ℂ) (l : ZMod n) : ℂ := hat (fun i ↦ ((f i).re : ℂ)) l

/-- Imaginary component of a complex field, Fourier transformed. -/
def imHat (f : ZMod n → ℂ) (l : ZMod n) : ℂ := hat (fun i ↦ ((f i).im : ℂ)) l

theorem hat_re_add_im (f : ZMod n → ℂ) (l : ZMod n) :
    hat f l = reHat f l + imHat f l * Complex.I := by
  rw [reHat, imHat, ← hat_mul_const, ← hat_add]
  simp only [Complex.re_add_im]

theorem reHat_neg (f : ZMod n → ℂ) (l : ZMod n) :
    reHat f (-l) = conj (reHat f l) := hat_real_neg (fun i ↦ (f i).re) l

theorem imHat_neg (f : ZMod n → ℂ) (l : ZMod n) :
    imHat f (-l) = conj (imHat f l) := hat_real_neg (fun i ↦ (f i).im) l

theorem conj_hat_neg (f : ZMod n → ℂ) (l : ZMod n) :
    conj (hat f (-l)) = reHat f l - imHat f l * Complex.I := by
  rw [hat_re_add_im, reHat_neg, imHat_neg, map_add, map_mul, Complex.conj_I,
    starRingEnd_self_apply, starRingEnd_self_apply, mul_neg, sub_eq_add_neg]

theorem two_reHat (f : ZMod n → ℂ) (l : ZMod n) :
    2 * reHat f l = hat f l + conj (hat f (-l)) := by
  rw [conj_hat_neg, hat_re_add_im]
  ring

theorem two_imHat_mul_I (f : ZMod n → ℂ) (l : ZMod n) :
    2 * (imHat f l * Complex.I) = hat f l - conj (hat f (-l)) := by
  rw [conj_hat_neg, hat_re_add_im]
  ring

theorem edge_closure (z : ZMod n → ℂ) (hn : 1 < n) :
    reHat (chord z 1) 1 = imHat (chord z 1) 1 * Complex.I := by
  apply sub_eq_zero.mp
  rw [← conj_hat_neg, hat_chord_neg_one z (one_ne_zero_of_lt hn), map_zero]

theorem hat_mul_opposite_re (f : ZMod n → ℂ) (l : ZMod n) :
    (hat f l * hat f (-l)).re = ‖reHat f l‖ ^ 2 - ‖imHat f l‖ ^ 2 := by
  rw [hat_re_add_im, hat_re_add_im, reHat_neg, imHat_neg]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.add_re,
    Complex.mul_im, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
  ring

theorem norm_hat_opposite (f : ZMod n → ℂ) (l : ZMod n) :
    ‖hat f l‖ ^ 2 + ‖hat f (-l)‖ ^ 2 = 2 * (‖reHat f l‖ ^ 2 + ‖imHat f l‖ ^ 2) := by
  rw [hat_re_add_im, hat_re_add_im, reHat_neg, imHat_neg]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.add_re,
    Complex.mul_im, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
  ring

end Erdos1045.Spectral
