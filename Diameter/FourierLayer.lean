module

public import Diameter.FourierProjection

/-!
# Edge coordinates on each chord layer

Both the positive frequency and the conjugate of its negative have the same
phase after factoring out the change from an edge to a longer chord.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate

namespace Erdos1045.Spectral

/-- Real transfer coefficient from adjacent edges to chords of length k. -/
def R (n j k : ℕ) : ℝ :=
  if j = 0 then k * sine n 1 / sine n k
  else sine n (k * j) * sine n 1 / (sine n j * sine n k)

def layerA (n h k : ℕ) : ℝ := (R n (h + 1) k + R n (h - 1) k) / 2

def layerB (n h k : ℕ) : ℝ := (R n (h + 1) k - R n (h - 1) k) / 2

theorem R_mul_u {n j : ℕ} (hj : 0 < j) (hjn : j < n) (k : ℕ) :
    R n j k * u n j = sine n (k * j) / sine n k := by
  have hs := (sine_pos hj hjn).ne'
  have h1 := (sine_pos (by decide : 0 < 1) (by omega : 1 < n)).ne'
  rw [R, ite_eq_right hj.ne', u, div_mul_div_comm]
  by_cases h : sine n k = 0
  · simp [h]
  field_simp

theorem phase_transfer {k : ℕ} (hk : 0 < k) (n l : ℕ) :
    phase n (k * l) = phase n ((k - 1) * l) * phase n l := by
  rw [← phase_add, Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel
    (by simpa using Nat.mul_le_mul_right l hk)]

variable {n : ℕ} [NeZero n]

theorem D_step (a : ZMod n) (k : ℕ) : D (k+1) a = 1 + w a * D k a := by
  simp only [D, sum_range_succ', Nat.cast_add, Nat.cast_one, mul_add, mul_one, w_add,
    Nat.cast_zero, mul_zero, w_zero, ← sum_mul]
  ring

theorem D_transfer {k l : ℕ} (hk : 0 < k) (hkn : k < n) (hl : l + 1 < n) :
    D (l + 1) (k : ZMod n) =
      phase n ((k - 1) * l) * (R n (l + 1) k : ℂ) * D (l + 1) (1 : ZMod n) := by
  rw [D_phase hk hkn, D_edge (by omega), phase_transfer hk]
  rw [← R_mul_u (by omega : 0 < l + 1) hl, Complex.ofReal_mul]
  ring

theorem D_step_phase {k l : ℕ} (hk : 0 < k) (hkn : k < n) (hl : 2 ≤ l) :
    1 - D l (k : ZMod n) =
      -((sine n (k * (l - 1)) / sine n k : ℝ) : ℂ) * phase n (k * l) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [show 2 + j = j + 1 + 1 by omega, D_step, D_phase hk hkn, w_natCast,
    Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one,
    phase_add, Nat.mul_add, Nat.mul_one, phase_add]
  ring

theorem D_transfer_neg {k l : ℕ} (hk : 0 < k) (hkn : k < n) (hl : 2 ≤ l) (hln : l < n) :
    conj (D (n - l + 1) (k : ZMod n)) =
      phase n ((k - 1) * l) * (R n (l - 1) k : ℂ) *
        conj (D (n - l + 1) (1 : ZMod n)) := by
  have hd (a : ZMod n) (ha : a ≠ 0) : conj (D (n - l + 1) a) = 1 - D l a := by
    rw [D_complement (by omega : l + 1 + (n - l + 1) = n + 2) (by omega) ha, map_sub,
      map_one, starRingEnd_self_apply, Nat.add_sub_cancel]
  have h1 := D_step_phase (by decide : 0 < 1) (by omega : 1 < n) hl
  simp only [Nat.cast_one, Nat.one_mul] at h1
  change 1 - D l (1 : ZMod n) = -(u n (l - 1) : ℂ) * phase n l at h1
  rw [hd _ (cast_ne_zero_of_pos_lt hk hkn), hd _ (one_ne_zero_of_lt (by omega)),
    D_step_phase hk hkn hl, h1, phase_transfer hk,
    ← R_mul_u (by omega : 0 < l - 1) (by omega : l - 1 < n), Complex.ofReal_mul]
  ring

theorem layer_hat (z : ZMod n → ℂ) {k : ℕ} (hk : 0 < k) (hkn : k < n)
    {l : ZMod n} (hl : l.val + 1 < n) :
    hat (chord z (k : ZMod n)) l =
      phase n ((k-1) * l.val) * (R n (l.val+1) k : ℂ) * hat (chord z 1) l := by
  rw [hat_chord z (cast_ne_zero_of_pos_lt hk hkn), hat_chord z (one_ne_zero_of_lt (by omega)),
    val_add_one hl, D_transfer hk hkn hl]
  ring

theorem layer_hat_neg (z : ZMod n → ℂ) {k : ℕ} (hk : 0 < k) (hkn : k < n)
    {l : ZMod n} (hl : 1 ≤ l.val) :
    conj (hat (chord z (k : ZMod n)) (-l)) =
      phase n ((k-1) * l.val) * (R n (l.val-1) k : ℂ) * conj (hat (chord z 1) (-l)) := by
  have := l.val_lt
  rcases hl.eq_or_lt with he | hl
  · have he' : l = 1 := by rw [← ZMod.natCast_zmod_val l, ← he, Nat.cast_one]
    rw [he', hat_chord_neg_one z (cast_ne_zero_of_pos_lt hk hkn),
      hat_chord_neg_one z (one_ne_zero_of_lt (by omega)), map_zero, mul_zero]
  rw [hat_chord z (cast_ne_zero_of_pos_lt hk hkn), hat_chord z (one_ne_zero_of_lt (by omega)),
    val_neg_add_one hl, map_mul, map_mul, D_transfer_neg hk hkn hl l.val_lt]
  ring

theorem layer_reHat (z : ZMod n → ℂ) {k : ℕ} (hk : 0 < k) (hkn : k < n)
    {l : ZMod n} (hl : 1 ≤ l.val) (hln : l.val + 1 < n) :
    reHat (chord z (k : ZMod n)) l = phase n ((k-1) * l.val) *
      ((layerA n l.val k : ℂ) * reHat (chord z 1) l +
        (layerB n l.val k : ℂ) * (imHat (chord z 1) l * Complex.I)) := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [two_reHat, layer_hat z hk hkn hln, layer_hat_neg z hk hkn hl,
    conj_hat_neg, hat_re_add_im, layerA, layerB]
  push_cast
  ring

theorem layer_imHat (z : ZMod n → ℂ) {k : ℕ} (hk : 0 < k) (hkn : k < n)
    {l : ZMod n} (hl : 1 ≤ l.val) (hln : l.val + 1 < n) :
    imHat (chord z (k : ZMod n)) l * Complex.I = phase n ((k-1) * l.val) *
      ((layerB n l.val k : ℂ) * reHat (chord z 1) l +
        (layerA n l.val k : ℂ) * (imHat (chord z 1) l * Complex.I)) := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [two_imHat_mul_I, layer_hat z hk hkn hln, layer_hat_neg z hk hkn hl,
    conj_hat_neg, hat_re_add_im, layerA, layerB]
  push_cast
  ring

/-- Evaluation of the edge covariance at the row (a,b), without the
frequency multiplicity or the overall scale. -/
def covariance (z : ZMod n → ℂ) (l : ZMod n) (a b : ℝ) : ℝ :=
  a ^ 2 * ‖reHat (chord z 1) l‖ ^ 2 +
    2 * a * b * (reHat (chord z 1) l * conj (imHat (chord z 1) l * Complex.I)).re +
    b ^ 2 * ‖imHat (chord z 1) l‖ ^ 2

theorem covariance_eq (z : ZMod n → ℂ) (l : ZMod n) (a b : ℝ) :
    covariance z l a b =
      ‖(a : ℂ) * reHat (chord z 1) l + (b : ℂ) * (imHat (chord z 1) l * Complex.I)‖ ^ 2 := by
  simp only [covariance, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem covariance_nonneg (z : ZMod n → ℂ) (l : ZMod n) (a b : ℝ) : 0 ≤ covariance z l a b := by
  rw [covariance_eq]
  exact sq_nonneg _

theorem layer_covariance (z : ZMod n → ℂ) {k : ℕ} (hk : 0 < k) (hkn : k < n)
    {l : ZMod n} (hl : 1 ≤ l.val) (hln : l.val + 1 < n) :
    ‖reHat (chord z (k : ZMod n)) l‖ ^ 2 =
      covariance z l (layerA n l.val k) (layerB n l.val k) ∧
    ‖imHat (chord z (k : ZMod n)) l‖ ^ 2 =
      covariance z l (layerB n l.val k) (layerA n l.val k) := by
  constructor
  · rw [layer_reHat z hk hkn hl hln, norm_mul, norm_phase, one_mul, covariance_eq]
  have h := congrArg norm (layer_imHat z hk hkn hl hln)
  rw [norm_mul, Complex.norm_I, mul_one, norm_mul, norm_phase, one_mul] at h
  rw [h, covariance_eq]

end Erdos1045.Spectral
