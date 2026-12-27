module

public import Diameter.FiltersTree

@[expose] public section

noncomputable section

namespace Erdos1045.Filters.Local

open Box Word Finset
open scoped Fin.NatCast

variable {m : ℕ} [NeZero m]

def NoFlip (s : Fin (2*m) → Bool) : Prop :=
  ∀ i, Box.score (Box.switch s i) ≤ Box.score s

theorem NoFlip.shift {s : Fin (2*m) → Bool} (h : NoFlip s) (t : Fin (2*m)) :
    NoFlip (fun i => s (i + t)) := by
  intro j
  rw [switch_shift, score_shift, score_shift]
  exact h _

def sigma {n : ℕ} (s : Fin n → Bool) (i : Fin n) : ℝ := if s i then 1 else -1

theorem sigma_field {n : ℕ} (s : Fin n → Bool) (i : Fin n) :
    field s i = amplitude n * sigma s i := by
  unfold field sigma
  split <;> ring

theorem sigma_anti {s : Fin (2*m) → Bool} (hs : Anti s) (i : Fin (2*m)) :
    sigma s (i + half m) = -sigma s i := by
  unfold sigma
  rw [hs]
  cases s i <;> simp

theorem sigma_sgn (x : ℕ) {i : ℕ} (hi : i < m) :
    sigma (word m x) (i : Fin (2*m)) = (sgn x i : ℝ) := by
  have he : (i : Fin (2*m)).val = i := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : i < 2*m)]
  rw [sigma, word_low (show (i : Fin (2*m)).val < m by omega), he, sgn]
  cases x.testBit i <;> simp

theorem abs_sgn (x i : ℕ) : |(sgn x i : ℝ)| = 1 := by
  unfold sgn
  split <;> simp

def off (m j i : ℕ) : ℝ :=
  if j = i then 0 else 16 * (amplitude (2*m)) ^ 2 * kernel (2*m) ((j : ℤ) - i)

omit [NeZero m] in
theorem coupling_error {p : List Price} {scale : ℕ} (ha : Accurate m scale p)
    {j i : ℕ} (hj : j < m) (hi : i < m) :
    |(coupling p j i : ℝ) - scale * off m j i| ≤ 1 := by
  by_cases e : j = i
  · simp [coupling, off, e]
  have h := ha (j - i + (i - j)) (by omega) (by omega)
  rw [coupling, off, ite_eq_right e, ite_eq_right e, Grid.integer_eq]
  unfold coefficient at h
  rcases lt_or_gt_of_ne e with he | he
  · rw [show ((j : ℤ) - i) = -((↑(j - i + (i - j) : ℕ)) : ℤ) by omega, kernel_neg]
    exact h
  · rw [show ((j : ℤ) - i) = ((↑(j - i + (i - j) : ℕ)) : ℤ) by omega]
    exact h

theorem off_sum (x : ℕ) {j : ℕ} (hj : j < m) :
    ∑ i ∈ range m, off m j i * (sgn x i : ℝ) =
      16 * amplitude (2*m) * (∑ i ∈ range m,
        kernel (2*m) ((j : ℤ) - i) * field (word m x) (i : Fin (2*m))) -
      16 * amplitude (2*m)^2 * kernel (2*m) 0 * (sgn x j : ℝ) := by
  let d := 16 * amplitude (2*m)^2 * kernel (2*m) 0 * (sgn x j : ℝ)
  have he : d = ∑ i ∈ range m, if j = i then d else 0 := by
    simp [hj]
  change _ = _ - d
  rw [he, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [sigma_field, sigma_sgn x (mem_range.mp hi), off]
  by_cases h : j = i
  · subst i
    simp only [d, ite_true, sub_self]
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    ring

theorem gain_off (x : ℕ) {j : ℕ} (hj : j < m) :
    ((2*m : ℕ) : ℝ)^2 * (Box.score (Box.switch (word m x) (j : Fin (2*m))) -
      Box.score (word m x)) =
    -(sgn x j : ℝ) * ∑ i ∈ range m, off m j i * (sgn x i : ℝ) := by
  have hs := anti_word m x
  have he : (j : Fin (2*m)).val = j := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : j < 2*m)]
  have ht := n_mul_T (field (word m x)) (field_half hs) (j : Fin (2*m))
  rw [he] at ht
  rw [switch_gain hs, off_sum x hj, sigma_field, sigma_sgn x hj]
  linear_combination (-4 * amplitude (2*m) * (sgn x j : ℝ)) * ht

theorem stable_of_noFlip {p : List Price} {scale x : ℕ}
    (ha : Accurate m scale p) (hf : NoFlip (word m x)) : Stable m p x := by
  intro j hj
  have h₀ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ((2*m : ℕ) : ℝ))
    (sub_nonpos.mpr (hf (j : Fin (2*m))))
  rw [gain_off x hj, neg_mul, neg_nonpos] at h₀
  have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) scale) h₀
  have h₂ : |(potential m p x j : ℝ) - (scale : ℝ) * ((sgn x j : ℝ) *
      ∑ i ∈ range m, off m j i * (sgn x i : ℝ))| ≤ m := by
    rw [potential, Int.cast_mul, Grid.total_eq]
    simp only [Int.cast_mul, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range m, (1 : ℝ) := by
        refine sum_le_sum fun i hi => ?_
        rw [show (sgn x j : ℝ) * ((coupling p j i : ℝ) * (sgn x i : ℝ)) -
            scale * ((sgn x j : ℝ) * (off m j i * (sgn x i : ℝ))) =
            (sgn x j : ℝ) * (sgn x i : ℝ) *
            ((coupling p j i : ℝ) - scale * off m j i) by ring,
          abs_mul, abs_mul, abs_sgn, abs_sgn, one_mul, one_mul]
        exact coupling_error ha hj (mem_range.mp hi)
      _ = (m : ℝ) := by simp
  have : -(m : ℝ) ≤ (potential m p x j : ℝ) := by linarith [(abs_le.mp h₂).1]
  exact_mod_cast this

end Erdos1045.Filters.Local
