module

public import Diameter.Defs
public import Diameter.BoxLocate
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Real Word
open scoped Fin.NatCast

def cutoff : ℝ := cos (3 * π / 8)

/-- Phase test on the complementary arcs. -/
def Aligned {n : ℕ} (s : Fin n → Bool) : Prop :=
  ∃ θ : ℝ, ∀ i : Fin n,
    (cutoff ≤ cos (θ + wave n 3 i.val) → s i = true) ∧
    (cos (θ + wave n 3 i.val) ≤ -cutoff → s i = false)

theorem cos_band {x : ℝ} (hl : -(3 * π / 8) ≤ x) (hu : x ≤ 3 * π / 8) :
    cutoff ≤ cos x := by
  have h := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [pi_pos] :
    3 * π / 8 ≤ π) (abs_le.mpr ⟨hl, hu⟩)
  rwa [cos_abs] at h

theorem cos_band_odd {x : ℝ} (hl : 5 * π / 8 ≤ x) (hu : x ≤ 11 * π / 8) :
    cos x ≤ -cutoff := by
  have h := cos_band (x := x - π) (by linarith) (by linarith)
  rw [cos_sub_pi] at h
  linarith

theorem phase_grid {m : ℕ} [NeZero m] (θ : ℝ) :
    ∃ (t : Fin (2 * m)) (p : ℤ) (u : ℝ),
      -11 ≤ p ∧ p ≤ 0 ∧ p - 1 ≤ u ∧ u ≤ p ∧
      ∀ k : ℕ, k < m →
        cos (θ + wave (2 * m) 3 ((k : Fin (2 * m)) + t).val) =
          cos (3 * π / 8 + π / (4 * m) * (12 * k - u)) := by
  have hm := NeZero.pos m
  have hr : (0 : ℝ) < m := by exact_mod_cast hm
  let z := (3 * π / 8 - θ) * m / (3 * π)
  let q := ⌊z⌋ + 1
  let u := 12 * (z - q)
  let p := ⌊u⌋ + 1
  let t : Fin (2 * m) := ⟨(q % (2 * m)).toNat, by
    have h := Int.emod_lt_of_pos q (by omega : (0 : ℤ) < 2 * m)
    omega⟩
  have hq : (t.val : ℤ) + 2 * m * (q / (2 * m)) = q := by
    have hn := Int.emod_nonneg q (by omega : (2 : ℤ) * m ≠ 0)
    dsimp only [t]
    rw [Int.toNat_of_nonneg hn, Int.emod_add_mul_ediv]
  have hl : -12 ≤ u ∧ u < 0 := by
    dsimp only [u, q]
    push_cast
    constructor <;> linarith [Int.floor_le z, Int.lt_floor_add_one z]
  have hpu : (p : ℝ) - 1 ≤ u ∧ u ≤ p := by
    dsimp only [p]
    push_cast
    constructor <;> linarith [Int.floor_le u, Int.lt_floor_add_one u]
  have hp : -11 ≤ p ∧ p ≤ 0 := by
    have h₁ : (-12 : ℝ) < p := by
      dsimp only [p]
      push_cast
      linarith [Int.lt_floor_add_one u, hl.1]
    have h₂ : (p : ℝ) < 1 := by linarith [hpu.1, hl.2]
    have h₃ : -12 < p := by exact_mod_cast h₁
    have h₄ : p < 1 := by exact_mod_cast h₂
    omega
  refine ⟨t, p, u, hp.1, hp.2, hpu.1, hpu.2, fun k hk => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d : ℤ,
      k + q = (↑((k : Fin (2 * m)) + t).val : ℤ) + 2 * m * d := by
    rw [Fin.val_add_eq_ite, Fin.val_natCast, Nat.mod_eq_of_lt (show k < 2 * m by omega)]
    split
    · refine ⟨q / (2 * m) + 1, ?_⟩
      rw [mul_add, mul_one]
      omega
    · exact ⟨q / (2 * m), by omega⟩
  have hd' : (k : ℝ) + q = (((k : Fin (2 * m)) + t).val : ℝ) + 2 * m * d := by
    exact_mod_cast hd
  rw [← cos_add_int_mul_two_pi (θ + _) (3 * d)]
  congr 1
  dsimp only [u, z, wave, angle]
  push_cast
  rw [show (((k : Fin (2 * m)) + t).val : ℝ) = k + (q : ℝ) - 2 * m * d by linarith]
  field_simp
  ring

theorem Aligned.located {m : ℕ} [NeZero m] {s : Fin (2 * m) → Bool} (h : Aligned s) :
    Located s := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨t, p, u, hpl, hpu, hlu, huu, he⟩ := phase_grid (m := m) θ
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have ht : (0 : ℝ) < π / (4 * m) := by positivity
  have hs : π / (4 * m) * m = π / 4 := by field_simp
  refine ⟨t, p, hpl, hpu, fun k hk => ?_⟩
  have hc := hθ ((k : Fin (2 * m)) + t)
  rw [he k hk] at hc
  let x := 3 * π / 8 + π / (4 * m) * (12 * k - u)
  have lower (a : ℕ) (ha : p + a * (m : ℤ) ≤ 12 * k) :
      3 * π / 8 + a * (π / 4) ≤ x := by
    have h' : (p : ℝ) + a * (m : ℝ) ≤ 12 * k := by exact_mod_cast ha
    rw [← hs]
    dsimp only [x]
    linarith [mul_le_mul_of_nonneg_left (show a * (m : ℝ) ≤ 12 * k - u by linarith) ht.le]
  have upper (a : ℕ) (ha : 12 * (k : ℤ) < p + a * (m : ℤ)) :
      x ≤ 3 * π / 8 + a * (π / 4) := by
    have h' : 12 * (k : ℝ) + 1 ≤ p + a * (m : ℝ) := by
      exact_mod_cast (show 12 * (k : ℤ) + 1 ≤ p + a * (m : ℤ) by omega)
    rw [← hs]
    dsimp only [x]
    linarith [mul_le_mul_of_nonneg_left (show 12 * (k : ℝ) - u ≤ a * (m : ℝ) by linarith) ht.le]
  refine ⟨fun h₁ h₂ => hc.2 ?_, fun h₁ h₂ => hc.1 ?_, fun h₁ => hc.2 ?_⟩
  · have hl := lower 1 (by simpa using h₁)
    have hu := upper 4 (by simpa using h₂)
    norm_num at hl hu
    change cos x ≤ -cutoff
    exact cos_band_odd (by linarith) (by linarith)
  · have hl := lower 5 (by simpa using h₁)
    have hu := upper 8 (by simpa using h₂)
    norm_num at hl hu
    change cutoff ≤ cos x
    rw [← cos_sub_two_pi x]
    exact cos_band (by linarith) (by linarith)
  · have hl := lower 9 (by simpa using h₁)
    have hu := upper 12 (by norm_num; omega)
    norm_num at hl hu
    change cos x ≤ -cutoff
    rw [← cos_sub_two_pi x]
    exact cos_band_odd (by linarith) (by linarith)

end Erdos1045.Box
