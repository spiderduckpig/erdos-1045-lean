module

public import Diameter.FiltersStability
import Diameter.BuildAfterFiltersOrientation

@[expose] public section

namespace Erdos1045.Filters.Local

open Box Grid Finset

/-- A lower bound on four times the scaled model energy in units of the
integer grid. The diagonal term is recovered from the sum of the multipliers. -/
def energyFloor (m limit : ℕ) (t : Grid.Tables) (p : List Price) : ℤ :=
  (m : ℤ) * (Grid.total t.w (2*m) - (2*m : ℕ)) +
  (2 * (Packed.sumFees (fees m p) : ℤ) - 4 * (limit : ℤ) - (m : ℤ)^2) * Grid.unit

theorem amount_formula (p : List Price) (m : ℕ) :
    Packed.sumFees (fees m p) =
    ∑ j ∈ range m, ∑ i ∈ range j, (lookup p (j - i)).amount := by
  have hs (f : ℕ → ℕ) (k : ℕ) :
      ((List.range k).map f).sum = ∑ i ∈ range k, f i := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.range_succ, ih, sum_range_succ]
  induction m with
  | zero => simp [Packed.sumFees, fees]
  | succ m ih =>
    rw [sum_range_succ, ← ih]
    have e : fees (m + 1) p = fees m p ++ (List.range m).map (fee p m) := by
      simp [fees, List.range_succ, fee, lookup]
    rw [e, Packed.sumFees, Packed.sumFees, List.map_append, List.sum_append, List.map_map, hs]
    rfl

theorem fee_value (p : List Price) (x j i : ℕ) :
    ((lookup p (j-i)).amount : ℝ) - 2 * (fee p j i).cost x =
      (lookup p (j-i)).signed * (1 - 2 * diff x j i) := by
  unfold Fee.cost Fee.applies fee diff Price.signed
  cases (lookup p (j - i)).diff <;> cases x.testBit i ^^ x.testBit j <;> simp <;> ring

theorem fee_lower {m scale : ℕ} {p : List Price} (h : Accurate m scale p)
    (x : ℕ) {j i : ℕ} (hj : j < m) (hi : i < j) :
    ((lookup p (j-i)).amount : ℝ) - 2 * (fee p j i).cost x ≤
      4 * (scale : ℝ) * term m x j i + 1 := by
  have h₀ := h (j - i) (by omega) (by omega)
  have h₁ : |1 - 2 * diff x j i| = 1 := by
    unfold diff
    cases x.testBit i ^^ x.testBit j <;> norm_num
  have h₂ : 4 * (scale : ℝ) * term m x j i =
      scale * coefficient m (j - i) * (1 - 2 * diff x j i) := by
    unfold term coefficient
    rw [Nat.cast_sub hi.le]
    ring
  rw [fee_value, h₂]
  have h₃ := mul_le_mul_of_nonneg_right h₀ (abs_nonneg (1 - 2 * diff x j i))
  rw [one_mul, ← abs_mul, h₁] at h₃
  linarith only [(abs_le.mp h₃).2]

theorem triangle_count (m : ℕ) :
    2 * (∑ j ∈ range m, ∑ _i ∈ range j, (1 : ℝ)) + m = (m : ℝ)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hs : ∑ _i ∈ range m, (1 : ℝ) = m := by simp
    rw [hs]
    linear_combination ih

theorem triangle_lower {m scale : ℕ} {p : List Price} (h : Accurate m scale p)
    (x : ℕ) :
    2 * (Packed.sumFees (fees m p) : ℝ) - 4 * cost (fees m p) x - (m : ℝ)^2 ≤
    4 * scale * (2 * ∑ j ∈ range m, ∑ i ∈ range j, term m x j i) := by
  have he : (∑ j ∈ range m, ∑ i ∈ range j,
        (((lookup p (j-i)).amount : ℝ) - 2 * (fee p j i).cost x)) ≤
      ∑ j ∈ range m, ∑ i ∈ range j, (4 * (scale : ℝ) * term m x j i + 1) :=
    sum_le_sum (fun j hj => sum_le_sum fun i hi =>
      fee_lower h x (mem_range.mp hj) (mem_range.mp hi))
  rw [amount_formula, cost_formula]
  simp only [Nat.cast_sum, sum_sub_distrib, ← mul_sum, sum_add_distrib] at he ⊢
  linarith only [he, triangle_count m, Nat.cast_nonneg (α := ℝ) m]

theorem square_sum (g : ℕ → ℕ → ℝ) (d : ℝ)
    (hs : ∀ i j, g i j = g j i) (hd : ∀ i, g i i = d) (m : ℕ) :
    ∑ j ∈ range m, ∑ i ∈ range m, g j i =
      2 * (∑ j ∈ range m, ∑ i ∈ range j, g j i) + m * d := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ (fun j => ∑ i ∈ range j, g j i)]
    simp only [sum_range_succ, hd, sum_add_distrib, ih]
    rw [show (∑ j ∈ range m, g j m) = ∑ j ∈ range m, g m j from
      sum_congr rfl (fun j _ => hs j m), Nat.cast_succ]
    ring

theorem diagonal_eq (m x scale : ℕ) :
    4 * (scale : ℝ) * term m x 0 0 =
      ∑ l ∈ range (2*m), Grid.weight (2*m) scale l := by
  simp only [term, diff, Bool.xor_self, Bool.toNat_false, Nat.cast_zero, mul_zero,
    sub_zero, mul_one, sub_self, kernel, wave, Int.cast_zero, Real.cos_zero]
  rw [Finset.sum_range]
  simp only [sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold Grid.weight
  ring

theorem diagonal_lower {m scale : ℕ} {t : Grid.Tables}
    (ht : Grid.tablesCheck (2*m) scale t = true) (x : ℕ) :
    ((Grid.total t.w (2*m) : ℝ) - (↑(2*m : ℕ) : ℝ)) ≤
      (Grid.unit : ℝ) * (4 * scale * term m x 0 0) := by
  rw [diagonal_eq, Grid.total_eq, mul_sum]
  have he : ((2*m : ℕ) : ℝ) = ∑ _l ∈ range (2*m), (1 : ℝ) := by simp
  rw [he, ← sum_sub_distrib]
  refine sum_le_sum fun l hl => ?_
  have h := (Grid.tablesCheck_sound ht (mem_range.mp hl)).1
  linarith [(abs_le.mp h).2]

theorem energyFloor_le {m scale limit x : ℕ} [NeZero m] {t : Grid.Tables} {p : List Price}
    (ht : Grid.tablesCheck (2*m) scale t = true) (ha : Accurate m scale p)
    (hc : cost (fees m p) x ≤ limit) :
    (energyFloor m limit t p : ℝ) ≤ (Grid.unit : ℝ) * (4 * (scale : ℝ) *
      (((2*m : ℕ) : ℝ)^2 * Box.score (word m x))) := by
  have hs : ∀ i, term m x i i = term m x 0 0 := by
    intro i
    simp [term, diff]
  rw [score_sum, square_sum _ _ (term_symm m x) hs]
  have hd := mul_le_mul_of_nonneg_left (diagonal_lower ht x) (Nat.cast_nonneg (α := ℝ) m)
  have htri := mul_le_mul_of_nonneg_right (triangle_lower ha x)
    (Nat.cast_nonneg (α := ℝ) Grid.unit)
  have hc' : (cost (fees m p) x : ℝ) ≤ limit := by exact_mod_cast hc
  have he := mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α := ℝ) Grid.unit)
  unfold energyFloor
  push_cast at hd ⊢
  linarith only [hd, htri, he]

end Erdos1045.Filters.Local
