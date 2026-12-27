module

public import Diameter.FiltersWord
public import Diameter.FiltersCost
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace Erdos1045.Filters

open Word Box Finset
open scoped Fin.NatCast

def lookup (p : List Price) (d : ℕ) := p.getD (d - 1) ⟨false, 0⟩

def fee (p : List Price) (j i : ℕ) : Fee := ⟨i, j, lookup p (j - i)⟩

theorem cost_formula (p : List Price) (m x : ℕ) :
    cost (fees m p) x = ∑ j ∈ range m, ∑ i ∈ range j, (fee p j i).cost x := by
  have hs (f : ℕ → ℕ) (k : ℕ) :
      ((List.range k).map f).sum = ∑ i ∈ range k, f i := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.range_succ, ih, sum_range_succ]
  induction m with
  | zero => simp [cost, fees]
  | succ m ih =>
    rw [sum_range_succ, ← ih]
    have e : fees (m + 1) p = fees m p ++ (List.range m).map (fee p m) := by
      simp [fees, List.range_succ, fee, lookup]
    rw [e, cost, cost, List.map_append, List.sum_append, List.map_map, hs]
    rfl

theorem triangle_sum (g : ℕ → ℕ → ℝ) (hs : ∀ i j, g i j = g j i)
    (hd : ∀ i, g i i = 0) (m : ℕ) :
    ∑ j ∈ range m, ∑ i ∈ range m, g j i =
      2 * ∑ j ∈ range m, ∑ i ∈ range j, g j i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ (fun j => ∑ i ∈ range j, g j i)]
    simp only [sum_range_succ, hd, add_zero, sum_add_distrib, ih]
    rw [show (∑ j ∈ range m, g j m) = ∑ j ∈ range m, g m j from
      sum_congr rfl (fun j _ => hs j m)]
    ring

noncomputable section

/-- The signed integer chosen for the price, interpreted as a real number. -/
def Price.signed (p : Price) : ℝ :=
  if p.diff then p.amount else -(p.amount : ℝ)

def diff (x j i : ℕ) : ℝ := ((x.testBit i ^^ x.testBit j).toNat : ℝ)

theorem diff_symm (x i j : ℕ) : diff x i j = diff x j i := by
  unfold diff
  rw [Bool.xor_comm]

theorem diff_le (x y j i : ℕ) : |diff x j i - diff y j i| ≤ 1 := by
  unfold diff
  cases x.testBit i ^^ x.testBit j <;> cases y.testBit i ^^ y.testBit j <;> norm_num

theorem fee_sub (p : List Price) (x y j i : ℕ) :
    ((fee p j i).cost x : ℝ) - (fee p j i).cost y =
    (diff x j i - diff y j i) * (lookup p (j-i)).signed := by
  unfold Fee.cost Fee.applies fee diff Price.signed
  cases (lookup p (j - i)).diff <;>
    cases x.testBit i ^^ x.testBit j <;> cases y.testBit i ^^ y.testBit j <;> simp

/-- The scale-free real coefficient of disagreement at separation d. -/
def coefficient (m d : ℕ) : ℝ :=
  16 * (Box.amplitude (2 * m)) ^ 2 * Box.kernel (2 * m) d

def Accurate (m scale : ℕ) (p : List Price) : Prop :=
  ∀ d, 0 < d → d < m →
    |(lookup p d).signed - (scale : ℝ) * coefficient m d| ≤ 1

def term (m x j i : ℕ) : ℝ :=
  4 * kernel (2 * m) ((j : ℤ) - i) * (amplitude (2 * m)) ^ 2 * (1 - 2 * diff x j i)

theorem term_symm (m x i j : ℕ) : term m x i j = term m x j i := by
  unfold term
  rw [diff_symm x i j, ← neg_sub (a := (j : ℤ)) (b := (i : ℤ)), kernel_neg]

theorem term_diag (m x y i : ℕ) : term m y i i - term m x i i = 0 := by
  simp [term, diff]

theorem term_difference (m x y j i : ℕ) (hij : i < j) :
    2 * (term m y j i - term m x j i) =
    (diff x j i - diff y j i) * coefficient m (j - i) := by
  unfold term coefficient
  rw [Nat.cast_sub hij.le]
  ring

theorem fee_le {m scale : ℕ} {p : List Price} (h : Accurate m scale p)
    (x y : ℕ) {j i : ℕ} (hj : j < m) (hi : i < j) :
    ((fee p j i).cost x : ℝ) - (fee p j i).cost y ≤
    (scale : ℝ) * (2 * (term m y j i - term m x j i)) + 1 := by
  rw [fee_sub, term_difference m x y j i hi]
  have hp := h (j - i) (by omega) (by omega)
  have hb := mul_le_mul (diff_le x y j i) hp (abs_nonneg _) zero_le_one
  rw [← abs_mul, one_mul] at hb
  linarith only [le_trans (le_abs_self _) hb]

theorem score_sum {m : ℕ} [NeZero m] (x : ℕ) :
    ((2 * m : ℕ) : ℝ)^2 * Box.score (word m x) =
    ∑ j ∈ range m, ∑ i ∈ range m, term m x j i := by
  rw [Box.score, n_sq_mul_V _ (field_half (anti_word m x)), mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hfield (k : ℕ) (hk : k ∈ range m) :
      field (word m x) (k : Fin (2 * m)) =
        if x.testBit k then -amplitude (2 * m) else amplitude (2 * m) := by
    have hk' := mem_range.mp hk
    have he : (k : Fin (2 * m)).val = k := by
      rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : k < 2 * m)]
    rw [field, word_low (show (k : Fin (2 * m)).val < m by omega), he]
    cases x.testBit k <;> simp
  rw [hfield _ hj, hfield _ hi, term, diff]
  cases x.testBit j <;> cases x.testBit i <;> simp <;> ring

theorem loss_eq_sum {m : ℕ} [NeZero m] (x : ℕ) :
    loss m x =
      ∑ j ∈ range m, ∑ i ∈ range j, 2 * (term m (balancedCode m) j i - term m x j i) := by
  rw [loss, mul_sub, ← word_balancedCode m, score_sum, score_sum,
    ← sum_sub_distrib]
  simp only [← sum_sub_distrib, ← mul_sum]
  apply triangle_sum (fun j i => term m (balancedCode m) j i - term m x j i)
  · intro i j
    rw [term_symm m (balancedCode m) i j, term_symm m x i j]
  · exact term_diag m x (balancedCode m)

/-- Uniform rounding control from the half-period kernel. Each unordered pair
costs at most one unit of error in the difference from the balanced word. -/
theorem cost_sub_le {m scale : ℕ} [NeZero m] {p : List Price} (h : Accurate m scale p)
    (x : ℕ) :
    (cost (fees m p) x : ℝ) - cost (fees m p) (balancedCode m) ≤
      (scale : ℝ) * loss m x + (m : ℝ)^2 := by
  rw [cost_formula, cost_formula, loss_eq_sum]
  simp only [Nat.cast_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range m, ∑ i ∈ range j, ((scale : ℝ) *
            (2 * (term m (balancedCode m) j i - term m x j i)) + 1) := by
      refine sum_le_sum (fun j hj => sum_le_sum fun i hi => ?_)
      exact fee_le h x (balancedCode m) (mem_range.mp hj) (mem_range.mp hi)
    _ ≤ _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one]
      apply add_le_add_right
      calc
        _ ≤ ∑ _j ∈ range m, (m : ℝ) :=
          sum_le_sum fun j hj => by exact_mod_cast (mem_range.mp hj).le
        _ = (m : ℝ)^2 := by simp [pow_two]

theorem cost_bound {m scale L : ℕ} [NeZero m] {p : List Price} (h : Accurate m scale p)
    {x : ℕ} (hL : loss m x < (L : ℝ)) :
    cost (fees m p) x ≤ cost (fees m p) (balancedCode m) + scale * L + m ^ 2 := by
  have he := cost_sub_le h x
  have h' := mul_le_mul_of_nonneg_left hL.le (Nat.cast_nonneg (α := ℝ) scale)
  have hr : (cost (fees m p) x : ℝ) ≤
      cost (fees m p) (balancedCode m) + (scale : ℝ) * (L : ℝ) + (m : ℝ)^2 := by
    linarith
  exact_mod_cast hr

theorem gap_invariant (m : ℕ) [NeZero m] (L : ℕ) :
    Invariant m (fun x => loss m x < (L : ℝ)) := by
  intro x hx
  obtain ⟨ht, hr⟩ := loss_invariant m x hx
  simp [ht, hr]

end

end Erdos1045.Filters
