module

public import Diameter.Defs
public import Diameter.EvenTrialScalar

/-!
# Edge increments and the neighbors of an opposite pair
-/

@[expose] public section

noncomputable section

namespace Erdos1045.EvenTrial

open Spectral Real
open scoped ComplexConjugate

variable {n m : ℕ} [NeZero n]

/-- Coordinates of the center increment relative to the edge of the reference polygon. -/
def stepField (n : ℕ) (p q : ℝ) : ℂ := ((p : ℂ) - q * Complex.I) / n

theorem stepField_re (n : ℕ) (p q : ℝ) : (stepField n p q).re = p / n := by
  rw [stepField, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
  simp

theorem stepField_im (n : ℕ) (p q : ℝ) : (stepField n p q).im = -q / n := by
  rw [stepField, ← Complex.ofReal_natCast, Complex.div_ofReal_im]
  simp

theorem stepField_sq (n : ℕ) (p q : ℝ) :
    ‖stepField n p q‖ ^ 2 = (p ^ 2 + q ^ 2) / (n : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, stepField_re, stepField_im]
  ring

def EdgeBound (C : ZMod n → ℂ) : Prop :=
  ∀ i, ∃ p q : ℝ, |p| ≤ 0.1 ∧ |q| ≤ Box.amplitude n ∧ chord C 1 i = stepField n p q

/-- A half turn of the regular polygon. -/
theorem w_half (hm : n = 2 * m) : w (m : ZMod n) = -1 := by
  rw [w_natCast, ← phase_add, ← two_mul, ← hm, phase_self]

theorem w_opposite (hm : n = 2 * m) (i : ZMod n) : w (i + (m : ZMod n)) = -w i := by
  rw [w_add, w_half hm, mul_neg_one]

theorem chord_length {k : ℕ} (hk : k < n) (i : ZMod n) :
    ‖w (i + (k : ZMod n)) - w i‖ = 2 * sine n k := by
  by_cases h₀ : k = 0
  · simp [h₀, sine]
  have hs := sine_pos (Nat.pos_of_ne_zero h₀) hk
  rw [w_add, ← mul_sub_one, w_natCast_sub_one, norm_mul, norm_w, one_mul,
    norm_mul, norm_phase, mul_one, norm_mul, Complex.norm_I, mul_one, norm_mul,
    Complex.norm_two, Complex.norm_of_nonneg hs.le]

theorem w_diff_ne {a : ZMod n} (ha : a ≠ 0) (i : ZMod n) :
    w (i + a) - w i ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  exact ha (add_left_cancel ((w_injective he).trans (add_zero i).symm))

theorem chord_mul (C : ZMod n → ℂ) (a i : ZMod n) :
    chord C a i * (w (i + a) - w i) = C (i + a) - C i := by
  by_cases ha : a = 0
  · simp [ha]
  exact div_mul_cancel₀ _ (w_diff_ne ha i)

private theorem midpoint_vectors (n : ℕ) [NeZero n] :
    w (1 : ZMod n) + 1 = 2 * (cos (π / n) : ℂ) * phase n 1 ∧
    w (1 : ZMod n) - 1 = 2 * (sin (π / n) : ℂ) * Complex.I * phase n 1 := by
  have h₁ : phase n 1 + conj (phase n 1) = 2 * (cos (π / n) : ℂ) := by
    rw [two_mul]
    apply Complex.ext <;>
      simp only [phase, Nat.cast_one, mul_one, Complex.add_re, Complex.add_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        add_neg_cancel, add_zero]
  have h₂ : conj (phase n 1) * phase n 1 = 1 := by
    rw [conj_phase, inv_mul_cancel₀ (phase_ne_zero _ _)]
  constructor
  · rw [← h₁, add_mul, h₂, ← w_natCast, Nat.cast_one]
  · simpa only [Nat.cast_one, sine, mul_one] using w_natCast_sub_one n 1

private theorem midpoint_norm (n : ℕ) [NeZero n] (p q t : ℝ) :
    ‖w (1 : ZMod n) + 1 + (t : ℂ) * (stepField n p q * (w (1 : ZMod n) - 1))‖ ^ 2 =
      4 * ((cos (π / n) + t * (sin (π / n) / n) * q) ^ 2 +
        (t * (sin (π / n) / n) * p) ^ 2) := by
  let x := cos (π / n) + t * (sin (π / n) / n) * q
  let y := t * (sin (π / n) / n) * p
  have hrot : Complex.I * ((p : ℂ) - q * Complex.I) = q + p * Complex.I := by
    rw [mul_sub, mul_left_comm Complex.I (q : ℂ), Complex.I_mul_I]
    ring
  have he : w (1 : ZMod n) + 1 + (t : ℂ) * (stepField n p q * (w (1 : ZMod n) - 1)) =
      2 * phase n 1 * ((x : ℂ) + y * Complex.I) := by
    rw [(midpoint_vectors n).1, (midpoint_vectors n).2, stepField]
    calc
      _ = 2 * phase n 1 * ((cos (π / n) : ℂ) +
        t * ((sin (π / n) : ℂ) / n) * (Complex.I * ((p : ℂ) - q * Complex.I))) := by ring
      _ = _ := by
        rw [hrot]
        unfold x y
        push_cast
        ring
  rw [he, norm_mul, norm_mul, norm_phase, Complex.norm_two, mul_one, mul_pow,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one]
  unfold x y
  ring

variable {C : ZMod n → ℂ}

theorem EdgeBound.edge_length (hb : EdgeBound C) (hn : 128 ≤ n) (i : ZMod n) :
    ‖C (i + 1) - C i‖ ≤ 2 * sin (π / n) * (1.6 / n) := by
  obtain ⟨p, q, hp, hq, he⟩ := hb i
  have hw : ‖w (i + 1) - w i‖ = 2 * sin (π / n) := by
    simpa only [Nat.cast_one, sine, mul_one] using chord_length (show 1 < n by omega) i
  have hr : ‖stepField n p q‖ ≤ 1.6 / n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [stepField_sq, div_pow]
    exact div_le_div_of_nonneg_right (edge_size hp (hq.trans (amplitude_bounds hn).2))
      (sq_nonneg _)
  rw [← chord_mul C 1 i, he, norm_mul, mul_comm, ← hw]
  exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)

theorem EdgeBound.neighbor (hb : EdgeBound C) (hn : 128 ≤ n) (i : ZMod n) :
    ‖w (i + 1) + w i + (shrink n : ℂ) * (C (i + 1) - C i)‖ ≤ 2 := by
  obtain ⟨p, q, hp, hq, he⟩ := hb i
  rw [← chord_mul C 1 i, he, w_add,
    show w i * w (1 : ZMod n) + w i + (shrink n : ℂ) * (stepField n p q * (w i * w (1 : ZMod n) - w i)) =
      w i * (w (1 : ZMod n) + 1 + (shrink n : ℂ) * (stepField n p q * (w (1 : ZMod n) - 1))) by ring,
    norm_mul, norm_w, one_mul]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [midpoint_norm]
  linarith only [neighboring hn hp hq]

end Erdos1045.EvenTrial
