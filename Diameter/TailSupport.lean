module

public import Diameter.Defs
public import Diameter.TailSlope

/-!
# Support estimates on the full finite grid

The unsigned estimate uses only a pointwise amplitude majorant. The
signed estimate charges the mismatch of a sign and its potential to
the deficit of the sign model.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Tail

open Finset

variable {n m : ℕ} [NeZero n] [NeZero m] {B S Q s : ℝ}

theorem V_expansion (q f : Fin n → ℝ) :
    Box.V q = Box.V f + mean (fun i => (q i - f i) * Box.T f i) + Box.V (q - f) := by
  have h := (Box.matrix_symmetric n).energy_add f (q - f)
  rw [add_sub_cancel] at h
  rw [mean_T]
  exact h

theorem dual_bound
    (best : ∀ t : Fin (2 * m) → Bool, Word.Anti t → Box.score t ≤ B)
    (f : Fin (2 * m) → ℝ) :
    Box.amplitude (2 * m) * mean (fun i => |Box.T f i|) ≤ B + Box.V f := by
  refine le_trans ?_ (Box.V_potential_bound best f)
  have hn : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have he : mean (fun i => |Box.T f i|) =
      2 * ∑ i, |Box.potential (Box.matrix (2 * m)) f i| := by
    rw [mean, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Box.T, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((2 * m : ℕ) : ℝ))]
    field_simp
  apply le_of_eq
  rw [he]
  ring

/-- Unsigned comparison from a pointwise amplitude error. -/
theorem support_upper (hn : 128 ≤ 2 * m)
    (best : ∀ t : Fin (2 * m) → Bool, Word.Anti t → Box.score t ≤ B)
    (q θ E : Fin (2 * m) → ℝ) (hQ : 0 ≤ Q) (hq : mean (fun i => q i ^ 2) ≤ Q ^ 2)
    (hS : 0 ≤ S) (hθ : Spectral.energy (realList (grid θ)) ≤ S ^ 2)
    (hE₀ : ∀ i, 0 ≤ E i)
    (hE : ∀ i, |q i| - Box.amplitude (2 * m) - omegaField θ i ≤ E i) :
    Box.V q ≤ B + 6.29 * 0.355 * Q * S / ((2 * m : ℕ) : ℝ) + 0.63 * Q * mean E := by
  have hp (i : Fin (2 * m)) : q i * Box.T q i ≤
      Box.amplitude (2 * m) * |Box.T q i| + |Box.T q i| * omegaField θ i +
      0.63 * Q * E i := by
    have ha := (le_abs_self (q i * Box.T q i)).trans_eq (abs_mul _ _)
    have hb := mul_le_mul_of_nonneg_right (hE i) (abs_nonneg (Box.T q i))
    have hc := mul_le_mul_of_nonneg_right (T_sup hn q hQ hq i) (hE₀ i)
    linarith only [ha, hb, hc]
  have hu := mean_le hp
  rw [mean_self_T, mean_add, mean_add, mean_mul, mean_mul (0.63 * Q)] at hu
  have hl := support_slope (even_two_mul m) hn q θ hQ hq hS hθ
  linarith only [hu, hl, dual_bound best q]

theorem signed_point {A σ q g Ω E : ℝ} (ha : 1.57 ≤ A) (hs : 0 ≤ s)
    (hσ : |σ| ≤ 1) (hΩ : -(2 * s) ≤ Ω)
    (hg : |g| ≤ 0.63 * 1.571) (he : |q - A * σ - σ * Ω| ≤ E) :
    (q - A * σ) * g ≤ |g| * Ω + (4 * s / 3.14) * (A * |g| - A * σ * g) +
      0.63 * 1.571 * E := by
  have hpos : 0 ≤ |g| - σ * g := by
    have hsg := mul_le_mul_of_nonneg_right hσ (abs_nonneg g)
    linarith only [hsg, le_abs_self (σ * g), abs_mul σ g]
  have h₁ := mul_le_mul_of_nonneg_right hΩ hpos
  have h₂ := mul_le_mul_of_nonneg_right ha (mul_nonneg hs hpos)
  have h₃ := mul_le_mul he hg (abs_nonneg _) ((abs_nonneg _).trans he)
  have h₄ := (le_abs_self ((q - A * σ - σ * Ω) * g)).trans_eq (abs_mul _ _)
  rw [show 4 * s / 3.14 = 200 * s / 157 by norm_num; ring]
  linarith only [h₁, h₂, h₃, h₄]

/-- Signed comparison with the refined angular coefficient when the input
word is known to have scaled deficit at most fifty. -/
theorem signed_upper (hn : 128 ≤ 2 * m)
    (best : ∀ t : Fin (2 * m) → Bool, Word.Anti t → Box.score t ≤ B)
    (w : Fin (2 * m) → Bool) (q θ E : Fin (2 * m) → ℝ)
    (hS : 0 ≤ S) (hθ : Spectral.energy (realList (grid θ)) ≤ S ^ 2)
    (hs : 0 ≤ s) (hΩ : ∀ i, -(2 * s) ≤ omegaField θ i)
    (hE : ∀ i, |q i - Box.field w i - (if w i then 1 else -1) * omegaField θ i| ≤ E i)
    (sharp : Bool) (hB : 0.256 ≤ B)
    (hloss : sharp = true → ((2 * m : ℕ) : ℝ) ^ 2 * (B - Box.score w) ≤ 50) :
    Box.V q ≤ B - (1 - 4 * s / 3.14) * (B - Box.score w) +
      (if sharp then 2.46 else 2.80) * S / ((2 * m : ℕ) : ℝ) +
      0.63 * 1.571 * mean E + 0.251 / 2 * mean (fun i => (q i - Box.field w i) ^ 2) := by
  let f := Box.field w
  let A := Box.amplitude (2 * m)
  have ha : 1.57 ≤ A := by
    unfold A
    linarith only [Real.pi_gt_d2, (amplitude_bounds_128 hn).1]
  have hf : mean (fun i => f i ^ 2) ≤ 1.571 ^ 2 := by
    rw [mean_field_sq]
    exact pow_le_pow_left₀ (Box.amplitude_pos (by omega)).le (amplitude_bounds_128 hn).2 2
  have hp (i : Fin (2 * m)) : (q i - f i) * Box.T f i ≤
      |Box.T f i| * omegaField θ i + (4 * s / 3.14) *
        (A * |Box.T f i| - f i * Box.T f i) + 0.63 * 1.571 * E i := by
    let σ : ℝ := if w i then 1 else -1
    have he : f i = A * σ := by
      unfold f A σ Box.field
      split <;> simp
    have he' := hE i
    change |q i - f i - σ * omegaField θ i| ≤ E i at he'
    rw [he] at he' ⊢
    exact signed_point ha hs (by unfold σ; split <;> norm_num) (hΩ i)
      (T_sup hn f (by norm_num) hf i) he'
  have hu := mean_le hp
  rw [mean_add, mean_add, mean_mul (4 * s / 3.14), mean_sub, mean_mul A, mean_self_T,
    mean_mul (0.63 * 1.571)] at hu
  have hd : A * mean (fun i => |Box.T f i|) - 2 * Box.V f ≤ B - Box.V f := by
    unfold A
    linarith only [dual_bound best f]
  have hd' := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 4 * s / 3.14)
  have hl := signed_slope (even_two_mul m) hn w θ hS hθ sharp hB hloss
  have hq := V_bound (even_two_mul m) hn (q - f)
  have hx := V_expansion q f
  change Box.V q ≤ B - (1 - 4 * s / 3.14) * (B - Box.V f) +
    (if sharp then 2.46 else 2.80) * S / ((2 * m : ℕ) : ℝ) +
    0.63 * 1.571 * mean E + 0.251 / 2 * mean (fun i => (q - f) i ^ 2)
  unfold f at *
  linarith only [hu, hd', hl, hq, hx]

end Erdos1045.Tail
