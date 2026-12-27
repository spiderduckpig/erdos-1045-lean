module

public import Diameter.Defs
public import Diameter.FourierEdge
import Diameter.BuildAfterFrozenEstimate

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

def ray (n : ℕ) [NeZero n] (i : ℕ) : ℂ := w (i : ZMod n)

def dot (z a : ℂ) : ℝ := (conj z * a).re

def turn (a b : ℂ) : ℝ := (conj a * b).im

theorem turn_dot (z a b c : ℂ) :
    turn a c * dot z b = turn b c * dot z a + turn a b * dot z c := by
  simp only [dot, turn, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

variable {n : ℕ} [NeZero n] {i j k d : ℕ}

theorem ray_turn_pos (hij : i < j) (hj : 2 * j < n) : 0 < turn (ray n i) (ray n j) := by
  rw [turn, ray, ray, conj_w, ← w_add,
    show -(i : ZMod n) + j = ((j - i : ℕ) : ZMod n) by rw [Nat.cast_sub hij.le]; ring,
    w_natCast, Spectral.phase, ← Complex.exp_add,
    show ((π * ((j - i : ℕ) : ℝ) / n : ℝ) : ℂ) * Complex.I +
         ((π * ((j - i : ℕ) : ℝ) / n : ℝ) : ℂ) * Complex.I =
         ((π * ((2 * (j - i) : ℕ) : ℝ) / n : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im]
  exact sine_pos (n := n) (j := 2 * (j - i)) (by omega) (by omega)

theorem ray_cut (hk : 2 * k ≤ n) (z : ℂ) (hz : 0 ≤ dot z (ray n 0)) :
    ∃ d ≤ k, (∀ i < d, 0 ≤ dot z (ray n i)) ∧ (∀ i, d ≤ i → i < k → dot z (ray n i) ≤ 0) := by
  classical
  by_cases h : ∃ i < k, dot z (ray n i) < 0
  · let d := Nat.find h
    obtain ⟨hd, he⟩ : d < k ∧ dot z (ray n d) < 0 := Nat.find_spec h
    have h₀ : 0 < d := Nat.pos_of_ne_zero (fun e => by rw [e] at he; exact he.not_ge hz)
    refine ⟨d, hd.le, fun i hi => le_of_not_gt (fun e => Nat.find_min h hi ⟨by omega, e⟩),
      fun i hi hik => ?_⟩
    rcases hi.eq_or_lt with e | hdi
    · exact e ▸ he.le
    have h₁ := ray_turn_pos (n := n) hdi (by omega)
    have h₂ := ray_turn_pos (n := n) h₀ (by omega)
    have h₃ := ray_turn_pos (n := n) (show 0 < i by omega) (by omega)
    have hn := mul_neg_of_pos_of_neg h₃ he
    rw [turn_dot] at hn
    exact le_of_mul_le_mul_left (by linarith only [hn, mul_nonneg h₁.le hz]) h₂
  · exact ⟨k, le_rfl, fun i hi => le_of_not_gt (fun e => h ⟨i, hi, e⟩),
      fun _ hi hik => (hik.not_ge hi).elim⟩

theorem cut_sum (f : ℕ → ℝ) (hd : d ≤ k) (h₁ : ∀ i < d, 0 ≤ f i)
    (h₂ : ∀ i, d ≤ i → i < k → f i ≤ 0) :
    ∑ i ∈ range k, |f i| = 2 * ∑ i ∈ range d, f i - ∑ i ∈ range k, f i := by
  have hpos : ∑ i ∈ range d, |f i| = ∑ i ∈ range d, f i :=
    sum_congr rfl (fun i hi => abs_of_nonneg (h₁ i (mem_range.mp hi)))
  have hneg : ∑ i ∈ range (k - d), |f (d + i)| = -∑ i ∈ range (k - d), f (d + i) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi =>
      abs_of_nonpos (h₂ _ (by omega) (by have := mem_range.mp hi; omega))
  have hsum (g : ℕ → ℝ) :
      ∑ i ∈ range k, g i = ∑ i ∈ range d, g i + ∑ i ∈ range (k - d), g (d + i) := by
    rw [← sum_range_add, Nat.add_sub_of_le hd]
  rw [hsum (fun i => |f i|), hsum f, hpos, hneg]
  ring

theorem norm_edge_sum (hk : k < n) : ‖D k (1 : ZMod n)‖ = u n k := by
  cases k with
  | zero => simp [D, u, sine]
  | succ k => exact norm_D_edge hk

theorem edge_sum_split (hd : d ≤ k) : D k (1 : ZMod n) =
    D d (1 : ZMod n) + ray n d * D (k - d) (1 : ZMod n) := by
  simp only [D, one_mul, ray, mul_sum, ← w_add, ← Nat.cast_add]
  rw [← sum_range_add, Nat.add_sub_of_le hd]

theorem sine_superadd {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≤ π / 2) :
    Real.sin x ^ 2 + Real.sin y ^ 2 ≤ Real.sin (x+y) ^ 2 := by
  have hx₁ := Real.sin_nonneg_of_mem_Icc (show x ∈ Set.Icc 0 π from ⟨hx, by linarith⟩)
  have hy₁ := Real.sin_nonneg_of_mem_Icc (show y ∈ Set.Icc 0 π from ⟨hy, by linarith⟩)
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hs
  have eq : Real.sin (x+y) ^ 2 - (Real.sin x ^ 2 + Real.sin y ^ 2) =
      2 * Real.sin x * Real.sin y * Real.cos (x + y) := by
    rw [Real.sin_add, Real.cos_add]
    linear_combination Real.sin y ^ 2 * Real.sin_sq_add_cos_sq x +
      Real.sin x ^ 2 * Real.sin_sq_add_cos_sq y
  apply sub_nonneg.mp
  rw [eq]
  positivity

theorem edge_superadd (hk : 2 * k ≤ n) (hd : d ≤ k) :
    u n d ^ 2 + u n (k - d) ^ 2 ≤ u n k ^ 2 := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have he : π * d / n + π * ((k - d : ℕ) : ℝ) / n = π * k / n := by
    rw [Nat.cast_sub hd]
    ring
  have hf : π * d / n + π * ((k - d : ℕ) : ℝ) / n ≤ π / 2 := by
    rw [he, div_le_iff₀ hn]
    have hk' : 2 * (k : ℝ) ≤ n := by exact_mod_cast hk
    linarith only [mul_le_mul_of_nonneg_left hk' Real.pi_pos.le]
  have ht := sine_superadd (by positivity) (by positivity) hf
  rw [he] at ht
  simp only [u, sine, div_pow, ← add_div]
  exact div_le_div_of_nonneg_right ht (sq_nonneg _)

theorem norm_diff_le_of_square (a b : ℂ)
    (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ‖a + b‖ ^ 2) :
    ‖a - b‖ ≤ ‖a + b‖ := by
  have e : ‖a - b‖ ^ 2 + ‖a + b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [e, h]

theorem edge_flip (hk : 2 * k ≤ n) (hd : d ≤ k) :
    ‖2 * D d (1 : ZMod n) - D k (1 : ZMod n)‖ ≤ ‖D k (1 : ZMod n)‖ := by
  rw [edge_sum_split hd, show ∀ a b : ℂ, 2*a - (a+b) = a-b by intros; ring]
  apply norm_diff_le_of_square
  rw [← edge_sum_split hd, norm_mul, ray, norm_w, one_mul]
  have h₀ := NeZero.pos n
  rw [norm_edge_sum (by omega), norm_edge_sum (by omega), norm_edge_sum (by omega)]
  exact edge_superadd hk hd

theorem dot_sum_ray (z : ℂ) (k : ℕ) :
    ∑ i ∈ range k, dot z (ray n i) = dot z (D k (1 : ZMod n)) := by
  simp only [D, one_mul, dot, ray, mul_sum, Complex.re_sum]

theorem dot_le (z a : ℂ) : dot z a ≤ ‖z‖ * ‖a‖ := by
  simpa only [dot, norm_mul, Complex.norm_conj] using Complex.re_le_norm (conj z * a)

theorem ray_projection_pos (hk : 2 * k ≤ n) (z : ℂ) (hz : 0 ≤ dot z (ray n 0)) :
    ∑ j ∈ range k, |dot z (ray n j)| ≤ ‖z‖ * ‖D k (1 : ZMod n)‖ := by
  obtain ⟨d,hd,h₁,h₂⟩ := ray_cut hk z hz
  rw [cut_sum (fun i => dot z (ray n i)) hd h₁ h₂, dot_sum_ray, dot_sum_ray]
  rw [show ∀ a b : ℂ, 2 * dot z a - dot z b = dot z (2 * a - b) by
    intro a b
    simp only [dot, two_mul, mul_sub, mul_add, Complex.add_re, Complex.sub_re]]
  exact (dot_le _ _).trans (mul_le_mul_of_nonneg_left (edge_flip hk hd) (norm_nonneg _))

theorem ray_projection (hk : 2 * k ≤ n) (z : ℂ) :
    ∑ j ∈ range k, |dot z (ray n j)| ≤ ‖z‖ * ‖D k (1 : ZMod n)‖ := by
  by_cases h : 0 ≤ dot z (ray n 0)
  · exact ray_projection_pos hk z h
  · have hn : 0 ≤ dot (-z) (ray n 0) := by
      simpa only [dot, map_neg, neg_mul, Complex.neg_re, neg_nonneg] using (lt_of_not_ge h).le
    simpa only [dot, map_neg, neg_mul, Complex.neg_re, abs_neg, norm_neg] using
      ray_projection_pos hk (-z) hn

theorem weighted_roots (hk : 2 * k ≤ n) {Q : ℝ} (hQ : 0 ≤ Q)
    (f : ℕ → ℝ) (hf : ∀ j < k, |f j| ≤ Q) :
    ‖∑ j ∈ range k, (f j : ℂ) * ray n j‖ ≤ Q * ‖D k (1 : ZMod n)‖ := by
  let z := ∑ j ∈ range k, (f j : ℂ) * ray n j
  change ‖z‖ ≤ Q * _
  rcases (norm_nonneg z).eq_or_lt with hz | hz
  · rw [← hz]
    positivity
  apply le_of_mul_le_mul_left _ hz
  calc
    ‖z‖ * ‖z‖ = dot z z := by
      rw [← sq, Complex.sq_norm, Complex.normSq_apply]
      simp only [dot, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    _ = ∑ j ∈ range k, f j * dot z (ray n j) := by
      change dot z (∑ j ∈ range k, (f j : ℂ) * ray n j) = _
      unfold dot
      rw [mul_sum, Complex.re_sum]
      exact sum_congr rfl fun i _ => by
        rw [mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
    _ ≤ ∑ j ∈ range k, Q * |dot z (ray n j)| := by
      refine sum_le_sum fun j hj => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hf j (mem_range.mp hj)) (abs_nonneg _)
    _ = Q * ∑ j ∈ range k, |dot z (ray n j)| := (mul_sum ..).symm
    _ ≤ Q * (‖z‖ * ‖D k (1 : ZMod n)‖) :=
      mul_le_mul_of_nonneg_left (ray_projection hk z) hQ
    _ = _ := by ring

end Erdos1045.Tail
