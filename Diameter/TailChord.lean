module

public import Diameter.Defs
public import Diameter.TailRoots

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {n : ℕ} [NeZero n]

theorem chord_mul (z : ZMod n → ℂ) (a i : ZMod n) :
    chord z a i * (w (i+a) - w i) = z (i+a) - z i := by
  by_cases ha : a = 0
  · simp [ha]
  · have h : w (i+a) ≠ w i := by
      intro e
      exact ha (add_left_cancel (show i+a = i+0 by rw [add_zero, w_injective e]))
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)

theorem chord_sum (hn : 1 < n) (z : ZMod n → ℂ) (i : ZMod n) (k : ℕ) :
    chord z (k : ZMod n) i * D k (1 : ZMod n) =
      ∑ j ∈ range k, chord z 1 (i + j) * ray n j := by
  have h : w (1 : ZMod n) ≠ 1 := fun e => one_ne_zero_of_lt hn (w_eq_one_iff.mp e)
  apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr h) (w_ne_zero i))
  rw [mul_assoc, ← mul_assoc (D k _), D_mul, one_mul,
    show (w (k : ZMod n) - 1) * w i = w (i + (k : ZMod n)) - w i by rw [w_add]; ring,
    chord_mul, sum_mul]
  calc
    z (i + (k : ZMod n)) - z i =
        ∑ j ∈ range k, (z (i + (j : ZMod n) + 1) - z (i+j)) := by
          simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] using
            (sum_range_sub (fun j : ℕ => z (i + (j : ZMod n))) k).symm
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [← chord_mul z 1 (i+(j : ZMod n)), ray, w_add, w_add]
      ring

def edgeReal (z : ZMod n → ℂ) (i : ZMod n) : ℝ := n * (chord z 1 i).re

def edgeImag (z : ZMod n → ℂ) (i : ZMod n) : ℝ := n * (chord z 1 i).im

theorem scaled_chord_sum (hn : 1 < n) (z : ZMod n → ℂ) (i : ZMod n) (k : ℕ) :
    (n : ℂ) * chord z (k : ZMod n) i * D k (1 : ZMod n) =
      (∑ j ∈ range k, (edgeReal z (i+j) : ℂ) * ray n j) +
      Complex.I * ∑ j ∈ range k, (edgeImag z (i+j) : ℂ) * ray n j := by
  rw [mul_assoc, chord_sum hn, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [edgeReal, edgeImag, Complex.ofReal_mul, Complex.ofReal_natCast]
  conv_lhs => arg 2; arg 1; rw [← Complex.re_add_im (chord z 1 (i+j))]
  ring

variable {P Q : ℝ} {z : ZMod n → ℂ}

theorem chord_bound_short (hn : 1 < n) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : ∀ i, |edgeReal z i| ≤ P) (hq : ∀ i, |edgeImag z i| ≤ Q)
    (k : ℕ) (hk : 2 * k ≤ n) (i : ZMod n) :
    n * ‖chord z (k : ZMod n) i‖ ≤ P + Q := by
  by_cases hk₀ : k = 0
  · simpa [hk₀] using add_nonneg hP hQ
  have hd : 0 < ‖D k (1 : ZMod n)‖ := by
    rw [norm_edge_sum (by omega)]
    exact u_pos (by omega) (by omega)
  apply le_of_mul_le_mul_right _ hd
  rw [← Complex.norm_natCast, ← norm_mul, ← norm_mul, scaled_chord_sum hn, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact weighted_roots hk hP (fun j => edgeReal z (i+j)) (fun j _ => hp _)
  · rw [norm_mul, Complex.norm_I, one_mul]
    exact weighted_roots hk hQ (fun j => edgeImag z (i+j)) (fun j _ => hq _)

theorem chord_bound (hn : 1 < n) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : ∀ i, |edgeReal z i| ≤ P) (hq : ∀ i, |edgeImag z i| ≤ Q)
    (a i : ZMod n) : n * ‖chord z a i‖ ≤ P + Q := by
  have base := chord_bound_short hn hP hQ hp hq
  by_cases ha : 2 * a.val ≤ n
  · simpa only [ZMod.natCast_zmod_val] using base a.val ha i
  · let : NeZero a := ⟨by intro h; simp [h] at ha⟩
    have h : 2 * (-a).val ≤ n := by rw [ZMod.val_neg_of_ne_zero]; omega
    rw [← chord_reverse z a i]
    simpa only [ZMod.natCast_zmod_val] using base (-a).val h (i + a)

theorem free_peak_of_edges (hn : 1 < n) {W : ℝ} (hW : 0 ≤ W)
    (hp : ∀ i, |edgeReal z i| ≤ 0.653 * n * W) (hq : ∀ i, edgeImag z i = 0)
    (a i : ZMod n) : ‖chord z a i‖ ≤ 0.653 * W := by
  have h := chord_bound hn (by positivity) le_rfl hp
    (fun j => (abs_eq_zero.mpr (hq j)).le) a i
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by positivity)
  linarith only [h]

theorem center_peak_of_edges (hn : 1 < n) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : ∀ i, |edgeReal z i| ≤ √2 * P) (hq : ∀ i, |edgeImag z i| ≤ Q)
    (a i : ZMod n) : n * ‖chord z a i‖ ≤ Q + √2 * P := by
  rw [add_comm]
  exact chord_bound hn (by positivity) hQ hp hq a i

end Erdos1045.Tail
