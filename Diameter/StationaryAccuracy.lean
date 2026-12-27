module

public import Diameter.StationaryEvaluator

/-! # Error propagation for the integer stationary system -/

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace Erdos1045.Stationary.Grid

variable {n : ℕ} {W : Directions n} {w : Fin n → ℂ} {Y : Input n}

private theorem coord_sub (z v : ℂ) (b : Bool) :
    coord (z-v) b = coord z b - coord v b := by cases b <;> rfl

private theorem coord_sum {m : ℕ} (f : Fin m → ℂ) (b : Bool) :
    coord (∑ k, f k) b = ∑ k, coord (f k) b := by cases b <;> simp [coord]

private theorem coord_mul (u : ℝ) (v : ℂ) (b : Bool) :
    coord (u * v) b = u * coord v b := by cases b <;> simp [coord]

private theorem coord_half (v : ℂ) (b : Bool) : coord (v/2) b = coord v b / 2 := by
  cases b <;> norm_num [coord, Complex.div_re, Complex.div_im, normSq_apply]

private theorem sum_error {m : ℕ} (r : ℝ) (f : Fin m → ℝ) (g : Fin m → ℤ) (a : ℝ)
    (h : ∀ i, |r * f i - (g i : ℝ)| ≤ a) :
    |r * (∑ i, f i) - (sumInt g : ℝ)| ≤ m * a := by
  rw [sumInt_eq, Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => |r * f i - (g i : ℝ)|)
    a (fun i _ => h i)

theorem logForce_error (Y : Input n) (i : Fin n) (b : Bool) :
    |4 * 10^96 * coord (logForce (points (decode Y)) i) b -
      ((4 * S * sumInt (fun j => logPart Y i j b) : ℤ) : ℝ)| ≤ 4 * 10^48 * (n : ℝ) := by
  rw [logForce, coord_sum]
  have h := sum_error (10^48)
    (fun j => coord (conj (2 / (points (decode Y) i - points (decode Y) j))) b)
    (fun j => logPart Y i j b) 1 (fun j => logPart_error Y i j b)
  simp only [Int.cast_mul, S, Int.cast_pow, Int.cast_ofNat]
  obtain ⟨hl,hu⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

theorem contactPart_eq (e : Edges n) (Y : Input n) (i k : Fin n) (b : Bool) :
    4 * 10^96 * coord (scatter (e k)
      ((weights (decode Y) k : ℂ) * chord (points (decode Y)) (e k) / 2) i) b =
    2 * (contactPart Y e i k b : ℝ) := by
  have hw : weights (decode Y) k = (L Y k : ℝ) / 10^48 := rfl
  have ht : 4 * 10^96 * coord
      ((weights (decode Y) k : ℂ) * chord (points (decode Y)) (e k) / 2) b =
      2 * ((L Y k * diff Y (e k).1 (e k).2 b : ℤ) : ℝ) := by
    rw [coord_half, coord_mul, chord, chord_coord, hw, Int.cast_mul]
    ring
  simp only [contactPart, scatter, coord_sub, Int.cast_sub]
  split_ifs <;> (try simp only [show coord 0 b = 0 by cases b <;> rfl, Int.cast_zero])
  all_goals linarith only [ht]

theorem contactForce_eq (e : Edges n) (Y : Input n) (i : Fin n) (b : Bool) :
    4 * 10^96 * coord (contactForce e (points (decode Y)) (weights (decode Y)) i) b =
    ((2 * sumInt (fun k => contactPart Y e i k b) : ℤ) : ℝ) := by
  rw [contactForce, coord_sum, sumInt_eq, Int.cast_mul, Int.cast_ofNat, Int.cast_sum,
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => contactPart_eq e Y i k b

private theorem weighted_error {u v : ℤ} {x : ℝ} (hu : |u| ≤ 100 * S)
    (hx : |10^48 * x - (v : ℝ)| ≤ 1) :
    |10^96 * (((u : ℝ) / 10^48) * x) - ((u*v : ℤ) : ℝ)| ≤ 10^50 := by
  have h : |(u : ℝ)| ≤ 100 * 10^48 := by unfold S at hu; exact_mod_cast hu
  rw [Int.cast_mul]
  have hid : 10^96 * (((u : ℝ) / 10^48) * x) - (u : ℝ) * v =
      (u : ℝ) * (10^48 * x - v) := by ring
  rw [hid, abs_mul]
  exact (mul_le_mul h hx (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem gaugeForce_error (hw : Nearby W w) (hy : Small Y) (i : Fin n) (b : Bool) :
    |4 * 10^96 * coord (gaugeForce w (gauges (decode Y)) i) b -
      ((4 * sumInt (fun k => G Y k * integerFrame W k i b) : ℤ) : ℝ)| ≤ 12 * 10^50 := by
  rw [gaugeForce, coord_sum]
  have h := sum_error (10^96) (fun k => coord
      ((gauges (decode Y) k : ℂ) * Stationary.frame w k i) b)
    (fun k => G Y k * integerFrame W k i b) (10^50) (by
      intro k
      rw [coord_mul]
      exact weighted_error (hy (.inr (.inr k))) (hw.frame k i b))
  rw [Int.cast_mul, Int.cast_ofNat]
  norm_num only [Nat.cast_ofNat] at h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

theorem gaugeEq_error (hw : Nearby W w) (hy : Small Y) (k : Fin 3) :
    |4 * 10^96 * gaugeRow w (points (decode Y)) k - (gaugeEq W Y k : ℝ)| ≤
      8 * (n : ℝ) * 10^50 := by
  have h := sum_error (10^96)
    (fun i => (points (decode Y) i * conj (Stationary.frame w k i)).re)
    (fun i => Z Y i false * integerFrame W k i false +
      Z Y i true * integerFrame W k i true) (2 * 10^50) (by
      intro i
      have hre := weighted_error (u := Z Y i false) (hy (.inl (i,false))) (hw.frame k i false)
      have him := weighted_error (u := Z Y i true) (hy (.inl (i,true))) (hw.frame k i true)
      rw [mul_re, conj_re, conj_im, mul_neg, sub_neg_eq_add, Int.cast_add]
      change |10^96 * (((Z Y i false : ℝ) / 10^48) * coord (Stationary.frame w k i) false +
        ((Z Y i true : ℝ) / 10^48) * coord (Stationary.frame w k i) true) - _| ≤ _
      change |10^96 * (((Z Y i false : ℝ) / 10^48) * _) - _| ≤ _ at hre
      change |10^96 * (((Z Y i true : ℝ) / 10^48) * _) - _| ≤ _ at him
      obtain ⟨a,b⟩ := abs_le.mp hre
      obtain ⟨c,d⟩ := abs_le.mp him
      exact abs_le.mpr ⟨by linarith only [a,c], by linarith only [b,d]⟩)
  rw [gaugeRow, gaugeEq, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  obtain ⟨hl,hu⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith only [hu], by linarith only [hl]⟩

theorem vertex_error (e : Edges n) (hn : n ≤ 126) (hw : Nearby W w) (hy : Small Y)
    (i : Fin n) (b : Bool) :
    |4 * 10^96 * coord (force e w (decode Y) i) b - (vertex e W Y i b : ℝ)| ≤ 10^54 := by
  rw [force, coord_sub, coord_sub, vertex, Int.cast_sub, Int.cast_sub, mul_sub, mul_sub,
    contactForce_eq]
  obtain ⟨hl,hu⟩ := abs_le.mp (logForce_error Y i b)
  obtain ⟨gl,gu⟩ := abs_le.mp (gaugeForce_error hw hy i b)
  have hn' : (n : ℝ) ≤ 126 := by exact_mod_cast hn
  exact abs_le.mpr ⟨by linarith only [hl,gu,hn'], by linarith only [hu,gl,hn']⟩

theorem accurate_eval (e : Edges n) (hn : n ≤ 126) (hw : Nearby W w) (hy : Small Y) :
    Accurate e w (eval e W) Y := by
  rintro (⟨i,b⟩ | (k | k))
  · exact vertex_error e hn hw hy i b
  · change |4 * 10^96 * (1 - ‖chord (points (decode Y)) (e k)‖ ^ 2 / 4) -
      ((4 * S^2 - denom Y (e k).1 (e k).2 : ℤ) : ℝ)| ≤ _
    rw [chord, ← normSq_eq_norm_sq, denom_eq]
    simp only [S, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring_nf
    norm_num
  · refine (gaugeEq_error hw hy k).trans ?_
    have hn' : (n : ℝ) ≤ 126 := by exact_mod_cast hn
    linarith only [hn']

end Erdos1045.Stationary.Grid
