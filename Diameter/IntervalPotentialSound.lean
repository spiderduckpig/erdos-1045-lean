module

public import Diameter.Defs
public import Diameter.IntervalPotentialMean

@[expose] public section

namespace Erdos1045.Filters.Potential

open Finset Grid SecantMatrix Tail
open scoped Fin.NatCast

variable {m : ℕ} [NeZero m] {t : Tables}

theorem uniform (h : valid m t) (hc : tablesCheck (2*m) (rate m) t = true)
    (x g : ℕ) (hx : ∀ i < m, (|value m t x i| + (m:ℤ)*200) * 10000000 ≤ floorScale m * g)
    (i : Fin (2*m)) : |Box.T (Box.field (word m x)) i| ≤ (g:ℝ) / 10000000 := by
  have low : ∀ i : Fin (2*m), i.val < m → |Sample.potential (word m x) i| ≤ (g:ℝ)/10000000 := by
    intro j hj
    have hu := close h hc x hj
    have hcast : (j.val : Fin (2*m)) = j := Fin.ext (by
      rw [Fin.val_natCast, Nat.mod_eq_of_lt j.isLt])
    rw [hcast] at hu
    have hh : (|(value m t x j.val:ℝ)| + (m:ℝ)*200) * 10000000 ≤ (floorScale m : ℝ) * g :=
      by exact_mod_cast hx j.val hj
    have hs := positive h hc
    have hf := mul_le_mul_of_nonneg_right (floor_le hc) (Nat.cast_nonneg (α := ℝ) g)
    apply (mul_le_mul_iff_right₀ hs).mp
    rw [← mul_div_assoc, le_div_iff₀ (by norm_num : (0:ℝ) < 10000000)]
    have he := abs_sub_abs_le_abs_sub (scale m * Sample.potential (word m x) j)
      (value m t x j.val : ℝ)
    rw [abs_mul, abs_of_pos hs] at he
    linarith only [he, hu, hh, hf]
  have bound : |Sample.potential (word m x) i| ≤ (g:ℝ)/10000000 := by
    rcases lt_or_ge i.val m with hi | hi
    · exact low i hi
    · rw [← half x i]
      apply low
      rw [Word.val_add_half]
      split <;> omega
  unfold Sample.potential at bound
  cases hsign : word m x i <;> simpa only [hsign, Bool.false_eq_true, ↓reduceIte, neg_mul,
    one_mul, abs_neg] using bound

theorem squares_bound (h : valid m t) (hc : tablesCheck (2*m) (rate m) t = true)
    (x : ℕ) (b : Bool) :
    let v := value m t x
    let c := (sumZ v m : ℝ) / (m * scale m)
    let f := dev (Sample.potential (word m x)) b c
    ((m:ℝ)*scale m)^2 * ∑ i ∈ range m, (f (i : Fin (2*m)))^2 ≤ (squares m v b : ℝ) := by
  dsimp only
  rw [squares, sumZ_eq (fun i => point m (value m t x) b i *
    point m (value m t x) b i), Fin.sum_univ_eq_sum_range (fun i => point m (value m t x) b i *
    point m (value m t x) b i), Int.cast_sum, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [Int.cast_mul, ← sq, ← mul_pow]
  have hp := point_le h hc x b (mem_range.mp hi)
  exact sq_le_sq.mpr (hp.trans (le_abs_self _))

theorem mean_bound (h : valid m t) (hc : tablesCheck (2*m) (rate m) t = true)
    (x d : ℕ) (b : Bool)
    (ht : squares m (value m t x) b * 100000000000000 ≤
      (m:ℤ) * (((m:ℤ) * floorScale m * d) * ((m:ℤ) * floorScale m * d))) :
    let c := (sumZ (value m t x) m : ℝ) / (m * scale m)
    let f := dev (Sample.potential (word m x)) b c
    mean (fun i => f i ^ 2) ≤ ((d:ℝ)/10000000)^2 := by
  let c := (sumZ (value m t x) m : ℝ) / (m * scale m)
  let f := dev (Sample.potential (word m x)) b c
  have he : ∀ i : Fin (2*m), f (i + Word.half m) ^ 2 = f i ^ 2 := by
    intro i
    unfold f dev
    rw [add_right_comm i, half, half]
  have hs := positive h hc
  have hm := NeZero.pos m
  have hp : (0:ℝ) < floorScale m := by exact_mod_cast h.1
  have hr : (squares m (value m t x) b : ℝ) * 100000000000000 ≤
      (m:ℝ) * (((m:ℝ) * floorScale m * d) * ((m:ℝ) * floorScale m * d)) := by exact_mod_cast ht
  have hu : (squares m (value m t x) b : ℝ) * 100000000000000 ≤
      (m:ℝ) * (((m:ℝ) * scale m * d) * ((m:ℝ) * scale m * d)) := by
    refine hr.trans ?_
    have hf := floor_le hc
    gcongr
  have hl : ((m:ℝ)*scale m)^2 * ∑ i ∈ range m, (f (i : Fin (2*m)))^2 ≤
      (squares m (value m t x) b : ℝ) := squares_bound h hc x b
  change mean (fun i => f i ^ 2) ≤ _
  rw [mean, Box.sum_half _ he]
  apply (mul_le_mul_iff_right₀ (show 0 < ((2*m:ℕ):ℝ) by positivity)).mp
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  push_cast
  apply (mul_le_mul_iff_right₀ (show 0 < ((m:ℝ)*scale m)^2 by positivity)).mp
  linarith only [hu, hl]

theorem sound (h : valid m t) (hc : tablesCheck (2*m) (rate m) t = true)
    {a : Sample} (ha : test m t a = true) : Sample.TD m a := by
  unfold test at ha
  simp only [Bool.and_eq_true, Packed.allRows_iff, decide_eq_true_eq] at ha
  refine ⟨uniform h hc _ _ ha.1, ?_⟩
  exact (dev_le _ a.diff _).trans (mean_bound h hc a.x a.d a.diff ha.2)

end Erdos1045.Filters.Potential
