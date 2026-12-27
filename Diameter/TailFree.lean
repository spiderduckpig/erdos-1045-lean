module

public import Diameter.Defs
public import Diameter.TailLower
public import Diameter.TailChord
public import Diameter.TailVariation
import Diameter.BuildGroup0114

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {n m : ℕ} [NeZero n] {v : ZMod n → ℂ} {p : ZMod n → ℝ} {W : ℝ}

theorem realList_neg (p : ZMod n → ℝ) (l : ZMod n) :
    hat (realList p) (-l) = conj (hat (realList p) l) :=
  hat_real_neg p l

theorem w_half (hm : n = 2 * m) : w (m : ZMod n) = -1 := by
  rw [w_natCast, ← Spectral.phase_add, ← two_mul, ← hm, Spectral.phase_self]

theorem hat_period_one (hm : n = 2 * m) (hv : ∀ i, v (i + m) = v i) :
    hat v 1 = 0 := by
  have h := hat_translate v m 1
  rw [show (fun i => v (i+m)) = v from funext hv, mul_one, w_half hm, neg_one_mul] at h
  exact neg_eq_self.mp h.symm

theorem chord_shift (hm : n = 2 * m) (hv : ∀ i, v (i + m) = v i) (a i : ZMod n) :
    chord v a (i+m) = -chord v a i := by
  rw [chord, add_right_comm i (m : ZMod n), hv, hv, w_add (i+a), w_add i (m : ZMod n),
    w_half hm, mul_neg_one, mul_neg_one, neg_sub_neg, ← neg_sub (w (i+a)) (w i), div_neg, chord]

theorem edgeReal_shift (hm : n = 2 * m) (hv : ∀ i, v (i + m) = v i) (i : ZMod n) :
    edgeReal v (i+m) = -edgeReal v i := by
  rw [edgeReal, edgeReal, chord_shift hm hv, Complex.neg_re, mul_neg]

theorem edgeReal_hat (v : ZMod n → ℂ) (l : ZMod n) :
    hat (realList (edgeReal v)) l = n * reHat (chord v 1) l := by
  unfold realList edgeReal
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, reHat,
    hat_const_mul]

theorem edgeImag_hat (v : ZMod n → ℂ) (l : ZMod n) :
    hat (realList (edgeImag v)) l = n * imHat (chord v 1) l := by
  unfold realList edgeImag
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, imHat,
    hat_const_mul]

theorem edge_mode_split (v : ZMod n → ℂ) (l : ZMod n) :
    n * hat (chord v 1) l =
      hat (realList (edgeReal v)) l + hat (realList (edgeImag v)) l * Complex.I := by
  rw [edgeReal_hat, edgeImag_hat, hat_re_add_im, mul_add, mul_assoc]

theorem edgeReal_closure (hn : 1 < n) (v : ZMod n → ℂ) :
    hat (realList (edgeReal v)) 1 = hat (realList (edgeImag v)) 1 * Complex.I := by
  rw [edgeReal_hat, edgeImag_hat, edge_closure v hn, mul_assoc]

theorem realList_zero (hz : ∀ i, p i = 0) (l : ZMod n) : hat (realList p) l = 0 := by
  simp [hat_apply, realList, hz]

theorem free_modes (hn : 1 < n) (hc : hat v 1 = 0) (hq : ∀ i, edgeImag v i = 0) :
    hat (realList (edgeReal v)) 0 = 0 ∧ hat (realList (edgeReal v)) 1 = 0 := by
  constructor
  · have h := edge_mode_split v 0
    rw [hat_chord_zero v (one_ne_zero_of_lt hn), hc, realList_zero hq,
      zero_mul, add_zero, mul_zero] at h
    exact h.symm
  · rw [edgeReal_closure hn v, realList_zero hq, zero_mul]

theorem free_mean (hn : 128 ≤ n) (he : Even n) (hp₀ : hat (realList p) 0 = 0)
    (hp₁ : hat (realList p) 1 = 0) :
    (n : ℝ)⁻¹ * ∑ i, p i ^ 2 ≤ 0.85 * n * V p := by
  rw [← real_parseval, V, ← mul_div_assoc, mul_sum, sum_div]
  refine sum_le_sum fun l _ => ?_
  by_cases h : 2 ≤ l.val ∧ l.val + 2 ≤ n
  · have h₁ := g_lower_128 hn he h.1 h.2
    change ‖hat (realList p) l‖ ^ 2 ≤
      0.85 * n * (g n l.val * ‖hat (realList p) l‖ ^ 2) / 2
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖hat (realList p) l‖)]
  · have hz : hat (realList p) l = 0 := by
      by_cases hl : l = 0
      · exact hl ▸ hp₀
      rcases eq_one_or_neg_one hl h with h₁ | h₁
      · rw [h₁, hp₁]
      · rw [h₁, realList_neg, hp₁, map_zero]
    change ‖hat (realList p) l‖ ^ 2 ≤
      0.85 * n * (g n l.val * ‖hat (realList p) l‖ ^ 2) / 2
    norm_num [hz]

theorem free_edge_sup (hn : 128 ≤ n) (hm : n = 2 * m)
    (hv : ∀ i, v (i + m) = v i) (hq : ∀ i, edgeImag v i = 0)
    (hW : 0 ≤ W) (hV : V (edgeReal v) ≤ W ^ 2) (i : ZMod n) :
    |edgeReal v i| ≤ 0.653 * n * W := by
  have hh := cast_ne_zero_of_pos_lt (n := n) (a := m) (by omega) (by omega)
  have hne : i ≠ i + (m : ZMod n) :=
    fun h => hh (add_left_cancel (h.symm.trans (add_zero i).symm))
  have hsub : ({i, i + (m : ZMod n)} : Finset (ZMod n)) ⊆ univ := subset_univ _
  have hb := sum_le_sum_of_subset_of_nonneg (f := fun j => edgeReal v j ^ 2)
    hsub (fun j _ _ => sq_nonneg _)
  rw [sum_pair hne, edgeReal_shift hm hv, neg_sq] at hb
  obtain ⟨h₀, h₁⟩ := free_modes (by omega : 1 < n) (hat_period_one hm hv) hq
  have ha := (free_mean hn ⟨m, by omega⟩ h₀ h₁).trans
    (mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 0.85 * (n : ℝ)))
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < (n : ℝ))] at ha
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [hb, ha, sq_nonneg ((n : ℝ) * W)]

theorem free_peak (hn : 128 ≤ n) (hm : n = 2 * m)
    (hv : ∀ i, v (i + m) = v i) (hq : ∀ i, edgeImag v i = 0)
    (hW : 0 ≤ W) (hV : V (edgeReal v) ≤ W ^ 2) (a i : ZMod n) :
    ‖chord v a i‖ ≤ 0.653 * W :=
  free_peak_of_edges (by omega) hW (free_edge_sup hn hm hv hq hW hV) hq a i

end Erdos1045.Tail
