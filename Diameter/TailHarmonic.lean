module

public import Diameter.Defs
public import Diameter.TailWord
public import Diameter.TailScale
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# First-harmonic localization in the finite sign model
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Tail

open Real

variable {n : ℕ} [NeZero n]

/-- The negative first-frequency character on the vertex grid. -/
def phase (i : Fin n) : ℂ := ZMod.stdAddChar (-(i.val : ZMod n))

theorem norm_phase (i : Fin n) : ‖phase i‖ = 1 :=
  Circle.norm_coe (ZMod.toCircle _)

theorem phase_add (i j : Fin n) : phase (i + j) = phase i * phase j := by
  unfold phase
  rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add, neg_add,
    ZMod.stdAddChar.map_add_eq_mul]

theorem phase_re (i : Fin n) :
    (phase i).re = cos (2 * π * (i.val : ℝ) / n) := by
  unfold phase
  have he := ZMod.stdAddChar_coe (N := n) (-(i.val : ℤ))
  push_cast at he
  rw [he]
  have hd : (2 * (π : ℂ) * Complex.I * -(i.val : ℂ) / n) =
      ((-(2 * π * (i.val : ℝ) / n) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hd, Complex.exp_ofReal_mul_I_re, cos_neg]

/-- Normalized first Fourier coefficient on the vertex grid. -/
def first (f : Fin n → ℝ) : ℂ :=
  (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i, phase i * (f i : ℂ)

theorem first_field (s : Fin n → Bool) :
    first (Box.field s) = mode (n : ℝ)⁻¹ (Box.amplitude n) phase s := by
  unfold first mode
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold Box.field
  split <;> simp

variable {m : ℕ} [NeZero m]

theorem phase_shift_re (hm : 3 ≤ m) : 0 ≤ (phase (runShift m)).re := by
  rw [phase_re]
  have hwidth : 4 * (runShift m).val ≤ 2 * m := by
    change 4 * Word.width m ≤ 2 * m
    unfold Word.width
    omega
  have hw : (4 : ℝ) * (runShift m).val ≤ ((2 * m : ℕ) : ℝ) := by
    exact_mod_cast hwidth
  apply cos_nonneg_of_neg_pi_div_two_le_of_le
  · exact le_trans (by linarith only [pi_pos] : -(π / 2) ≤ 0) (by positivity)
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((2 * m : ℕ) : ℝ))]
    linarith only [mul_le_mul_of_nonneg_left hw pi_pos.le]

/-- A direct first-mode estimate for the actual balanced grid field. -/
theorem balanced_first (hn : 10000 ≤ 2 * m) {s : Fin (2 * m) → Bool}
    (hs : Word.Balanced s) : ‖first (Box.field s)‖ ≤ 6 * ((2 * m : ℕ) : ℝ)⁻¹ := by
  rw [first_field]
  exact balanced_mode (by omega : 3 ≤ m) (by positivity)
    (Box.amplitude_pos (by omega)).le (amplitude_bounds hn).2
    norm_phase phase_add (phase_shift_re (by omega)) hs

/-- Discrete sign estimates needed for the large-order comparison. -/
structure Model (m : ℕ) [NeZero m] (B : ℝ) : Prop where
  best : ∀ s : Fin (2 * m) → Bool, Word.Anti s → Box.score s ≤ B
  improve : ∀ s : Fin (2 * m) → Bool, Word.Anti s → ¬ Word.Balanced s →
    ((2 * m : ℕ) : ℝ) ^ 2 * (B - Box.score s) ≤ 135 →
      ∃ t, Word.Anti t ∧ changes s t ≤ 4 ∧
        6 ≤ ((2 * m : ℕ) : ℝ) ^ 2 * (Box.score t - Box.score s)
  gap : ∀ s : Fin (2 * m) → Bool, Word.Anti s → ¬ Word.Balanced s →
    10 ≤ ((2 * m : ℕ) : ℝ) ^ 2 * (B - Box.score s)

theorem Model.near_first {B E R : ℝ} (model : Model m B) (hn : 10000 ≤ 2 * m)
    {s : Fin (2 * m) → Bool} (hs : Word.Anti s)
    (hbudget : ((2 * m : ℕ) : ℝ) ^ 2 * (B - Box.score s) ≤ 135)
    (hR : R ≤ 22 * ((2 * m : ℕ) : ℝ)⁻¹)
    (hE : E ≤ 0.04 * R + 6 * (((2 * m : ℕ) : ℝ)⁻¹) ^ 2) :
    2 * ‖first (Box.field s)‖ + 2 * E ≤ 0.061 := by
  obtain ⟨t, _, hbal, hc⟩ :=
    near_balanced Word.Anti Word.Balanced Box.score (sq_nonneg _) model.best
      model.improve s hs hbudget
  have ht := balanced_first hn hbal
  rw [first_field] at ht ⊢
  exact harmonic_bound (by positivity) (inv_order_bound (by exact_mod_cast hn))
    (Box.amplitude_pos (by omega)).le (amplitude_bounds hn).2 norm_phase s t hc ht hR hE

end Erdos1045.Tail
