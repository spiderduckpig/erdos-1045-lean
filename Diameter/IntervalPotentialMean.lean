module

public import Diameter.Defs
public import Diameter.IntervalPotentialValue
public import Diameter.IntervalPotentialTest

@[expose] public section

namespace Erdos1045.Filters.Potential

open Finset Grid SecantMatrix Tail
open scoped Fin.NatCast

variable {m : ℕ} [NeZero m] {t : Tables}

noncomputable def dev {n : ℕ} [NeZero n] (f : Fin n → ℝ) (b : Bool) (c : ℝ) (i : Fin n) :=
  if b then f (i+1) - f i else f i - c

theorem dev_le {n : ℕ} [NeZero n] (f : Fin n → ℝ) (b : Bool) (c : ℝ) :
    (if b then mean (fun i => (f (i+1) - f i)^2) else mean (fun i => f i ^ 2) - (mean f)^2)
      ≤ mean (fun i => (dev f b c i)^2) := by
  cases b
  · simp only [dev, Bool.false_eq_true, ↓reduceIte]
    have he : (fun i => (f i - c)^2) = fun i => f i ^ 2 - 2*c*f i + c^2 := by
      funext i
      ring
    rw [he, mean_add, mean_sub, mean_mul, mean_const]
    nlinarith only [sq_nonneg (mean f - c)]
  · exact le_rfl

omit [NeZero m] in
theorem pos_lt {i : ℕ} (hi : i < m) : pos m i < m := by
  unfold pos
  split <;> omega

theorem add_eq (x : ℕ) {i : ℕ} (_hi : i < m) :
    Sample.potential (word m x) ((i : Fin (2*m)) + 1) =
    Sample.potential (word m x) (pos m i : Fin (2*m)) := by
  rw [← Nat.cast_add_one, pos]
  split
  next h =>
    rw [h, Nat.cast_zero]
    have hh : (m : Fin (2*m)) = 0 + Word.half m := by
      rw [zero_add]
      apply Fin.ext
      rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rfl
    rw [hh, half]
  · rfl

omit [NeZero m] in
theorem positive (h : valid m t) (hc : tablesCheck (2*m) (rate m) t = true) :
    0 < scale m := lt_of_lt_of_le (by exact_mod_cast h.1) (floor_le hc)

theorem point_le (h : valid m t) (hc : tablesCheck (2*m) (rate m) t = true)
    (x : ℕ) (b : Bool) {i : ℕ} (hi : i < m) :
    let v := value m t x
    let c := (sumZ v m : ℝ) / (m * scale m)
    |(m:ℝ) * scale m * dev (Sample.potential (word m x)) b c (i : Fin (2*m))| ≤
      (point m v b i : ℝ) := by
  let v := value m t x
  let c := (sumZ v m : ℝ) / (m * scale m)
  let f := Sample.potential (word m x)
  have ha : |scale m * f i - (v i : ℝ)| ≤ (m:ℝ)*200 := close h hc x hi
  have hb : |scale m * f (pos m i) - (v (pos m i) : ℝ)| ≤ (m:ℝ)*200 :=
    close h hc x (pos_lt hi)
  change |(m:ℝ) * scale m * dev f b c (i : Fin (2*m))| ≤ (point m v b i : ℝ)
  cases b
  · have hp := positive h hc
    have ht : 0 < (m:ℝ) * scale m := mul_pos (by exact_mod_cast NeZero.pos m) hp
    have he : (m:ℝ) * scale m * c = sumZ v m := mul_div_cancel₀ _ ht.ne'
    simp only [dev, point, Bool.false_eq_true, ↓reduceIte]
    push_cast
    rw [show (m:ℝ) * scale m * (f i - c) =
      ((m:ℝ) * v i - sumZ v m) + m * (scale m * f i - (v i : ℝ)) by
        rw [mul_sub, he]; ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left ha (by positivity)))
  · have he : f ((i : Fin (2*m)) + 1) = f (pos m i) := add_eq x hi
    simp only [dev, point, ↓reduceIte, he]
    push_cast
    rw [mul_assoc, abs_mul, Nat.abs_cast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show scale m * (f (pos m i) - f i) =
        ((v (pos m i) : ℝ) - v i) +
          ((scale m * f (pos m i) - (v (pos m i) : ℝ)) - (scale m * f i - (v i : ℝ))) by ring]
    apply (abs_add_le _ _).trans
    exact add_le_add le_rfl ((abs_sub _ _).trans ((add_le_add hb ha).trans (by linarith)))

end Erdos1045.Filters.Potential
