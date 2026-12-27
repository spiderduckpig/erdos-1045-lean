module

public import Diameter.Defs
public import Diameter.RegularGridError

@[expose] public section

noncomputable section

namespace Erdos1045.RegularGrid

open Spectral Perimeter Real

variable {n k j : ℕ}

theorem raw_close (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) (hk : k ≤ n/2) :
    Close (sine n k) ((raw n k : ℝ)/W) := by
  obtain ⟨ha,hb⟩ := raw_bounds he hl hu hk
  change Close (sin (angle n k)) _
  refine ⟨abs_sin_le_one _, ?_⟩
  have heq : sin (angle n k) - (raw n k : ℝ)/W =
      (sin (angle n k)*W - raw n k) / W := by
    rw [sub_div, mul_div_cancel_right₀ _ W_pos.ne']
  rw [heq, abs_div, abs_of_pos W_pos, div_le_iff₀ W_pos, abs_le]
  norm_num [W] at ha hb ⊢
  constructor <;> linarith

theorem raw_pos (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) (hk : k ∈ layers n) :
    0 < raw n k := by
  have h := S_pos he hl hu hk
  unfold S at h
  exact lt_of_lt_of_le h (Nat.div_le_self _ _)

theorem fold_close (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) (hj : j ≤ n) :
    Close (sine n j) ((foldS n j : ℝ)/W) := by
  let : NeZero n := ⟨by omega⟩
  by_cases h : j ≤ n/2
  · rw [foldS, min_eq_left (by omega)]
    exact raw_close he hl hu h
  rw [foldS, min_eq_right (by omega), ← sine_reflect hj]
  exact raw_close he hl hu (by omega)

theorem fold_pos (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) (hj : 0 < j) (hj' : j < n) :
    0 < foldS n j := by
  apply raw_pos he hl hu
  rw [mem_layers]
  omega

theorem fold_lower (hl : 16 ≤ n) (hu : n ≤ 126) (hj : 0 < j) (hj' : j < n) :
    1/100 ≤ sine n j := by
  let : NeZero n := ⟨by omega⟩
  by_cases h : j ≤ n/2
  · exact sine_lower hl hu (mem_layers.mpr ⟨hj,h⟩)
  rw [← sine_reflect hj'.le]
  exact sine_lower hl hu (mem_layers.mpr ⟨by omega,by omega⟩)

theorem full_close (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) (j : ℕ) :
    Close (sine n j) ((fullS n j : ℝ)/W) := by
  have hn : 0 < n := by omega
  have h := fold_close he hl hu (Nat.mod_lt j hn).le
  have heq : π*j/n = π*(j%n : ℕ)/n + (j/n : ℕ)*π := by
    have ht : ((j%n : ℕ) : ℝ) + (n : ℝ) * (j/n : ℕ) = j := by
      exact_mod_cast Nat.mod_add_div j n
    rw [← ht]
    field_simp
  rw [sine, heq, sin_add_nat_mul_pi, fullS]
  split
  next hev =>
    rw [(Nat.even_iff.mpr hev).neg_one_pow, one_mul, Int.cast_natCast]
    exact h
  next hod =>
    have ho : Odd (j/n) := Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp hod)
    rw [ho.neg_one_pow, neg_one_mul, Int.cast_neg, Int.cast_natCast, neg_div]
    exact h.neg

theorem integer_quotient {a b c d : ℝ} {i j k l u v : ℤ}
    (ha : Close a ((i : ℝ)/W)) (hb : Close b ((j : ℝ)/W))
    (hc : Close c ((k : ℝ)/W)) (hd : Close d ((l : ℝ)/W))
    (hc' : 1/100 ≤ c) (hd' : 1/100 ≤ d) (hk : 0 < k) (hl : 0 < l)
    (hv : 0 < v) (hf : |(u : ℝ) / v| ≤ 126) :
    |100 * (D : ℝ) * (((u : ℝ)/v) * (a*b) / (c*d)) -
      (((100 * (D : ℤ) * u * i * j) / (v * k * l) : ℤ) : ℝ)| ≤ 2 := by
  apply to_floor (by positivity)
  have h := guarded_error ha hb hc hd hc' hd' hf
  push_cast
  have hw := W_pos
  convert h using 2
  congr 1
  field_simp

end Erdos1045.RegularGrid
