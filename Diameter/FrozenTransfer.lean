module

public import Diameter.Defs
public import Diameter.FrozenCompare
public import Diameter.FrozenFirst

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real
open Tail (first mean)

variable {n m : ℕ} [NeZero n] [NeZero m] {a : State} {r : Row} {f : Fields (2 * m)}

theorem first_sub (u v : Fin n → ℝ) : first (u - v) = first u - first v := by
  simp only [first, Pi.sub_apply, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]

theorem first_coeff (u : Fin n → ℝ) : first u = Box.coeff u 1 := by
  rw [Tail.first_eq_hat, Box.coeff, Nat.cast_one]
  rfl

theorem first_bound (he : Even n) (hn : 128 ≤ n) {u : Fin n → ℝ}
    {d : ℝ} (hd : RMS u d) : √2 * ‖first u‖ ≤ d := by
  apply le_of_sq_le_sq _ hd.pos
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [Box.V_nonneg u, Tail.V_harmonic he hn u, hd.sq]

theorem first_triangle (u v : Fin n → ℝ) :
    √2 * ‖first u‖ ≤ √2 * ‖first v‖ + √2 * ‖first (u - v)‖ := by
  rw [first_sub, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [norm_sub_norm_le (first u) (first v)])
    (Real.sqrt_nonneg _)

theorem first_small (hn : 128 ≤ 2 * m) {w : Fin (2 * m) → Bool}
    (hw : √2 * scaledFirst w ≤ 25) : √2 * ‖first (Box.field w)‖ ≤ 25 / 128 := by
  have h₁ : (128 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hn
  unfold scaledFirst at hw
  rw [first_coeff]
  linarith only [hw, mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ √2 * ‖Box.coeff (Box.field w) 1‖ by positivity)]

theorem FieldData.discrepancy (h : FieldData a f) (ha : Spectral a)
    (hp : a.P = √2 * ‖first f.q‖)
    (hnear : a.d < 27 → √2 * scaledFirst f.word ≤ 25)
    (hr : r.Valid) (hb : Ready a r) (hq : a.Q ≤ r.q) (hu : r.useWord = true)
    (hd : a.d < 27) : a.P ≤ 25 / 128 + r.diff := by
  rw [hp]
  apply (first_triangle f.q (Box.field f.word)).trans
  exact add_le_add (first_small (h.order_ge ha) (hnear hd))
    (first_bound (even_two_mul m) (h.order_ge ha)
      ((h.deviation ha hr hb (hr.after hu) hq).mono (Row.rms_le ha hr hb)))

theorem FieldData.spectral (h : FieldData a f) (hs : ScoreData a f)
    (hn : 128 ≤ a.n) (hS : 0 ≤ a.S) (hW : 0 ≤ a.W) (hQ : 0 ≤ a.Q)
    (hp : a.P = √2 * ‖first f.q‖) (hB : 0.256 ≤ a.B) (hw : Word.Anti f.word) :
    Spectral a := by
  have hn' : 128 ≤ 2 * m := by rw [h.order] at hn; exact_mod_cast hn
  refine ⟨hn, hS, hW, hQ, by rw [hp]; positivity, by rw [hs.model]; exact Box.V_nonneg _,
    ?_, hB, ?_⟩
  · rw [hs.loss]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hs.best f.word hw))
  · rw [hs.model, hp, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← h.radial]
    exact Tail.V_harmonic (even_two_mul m) hn' f.q

theorem Spectral.first_le (ha : Spectral a) : a.P ≤ a.Q := by
  apply le_of_sq_le_sq _ ha.radial₀
  linarith only [ha.spectral, ha.value₀]

end Erdos1045.Frozen
