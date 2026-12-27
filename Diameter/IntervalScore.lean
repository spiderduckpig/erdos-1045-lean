module

public import Diameter.Defs
public import Diameter.FiltersPrices
public import Diameter.IntervalTrials
import Diameter.BuildAfterFiltersImprovement

@[expose] public section

namespace Erdos1045.GridModel

open Finset Filters Filters.Grid

/-- Number of triangles of a symmetric matrix meeting a given diagonal. -/
def copies (d : ℕ) : ℤ := if d = 0 then 1 else 2

theorem sum_by_distance (f : ℕ → ℕ → ℝ) (symm : ∀ i j, f i j = f j i) (m : ℕ) :
    ∑ j ∈ range m, ∑ i ∈ range m, f j i =
    ∑ d ∈ range m, (copies d : ℝ) * ∑ i ∈ range (m-d), f (i+d) i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrow :
        (∑ j ∈ range (m+1), ∑ i ∈ range (m+1), f j i) =
          (∑ j ∈ range m, ∑ i ∈ range m, f j i) + 2 * (∑ i ∈ range m, f m i) + f m m := by
      rw [sum_range_succ]
      simp only [sum_range_succ, sum_add_distrib]
      rw [show (∑ j ∈ range m, f j m) = ∑ i ∈ range m, f m i from
        sum_congr rfl (fun i _ => symm i m)]
      ring
    have hstep :
        (∑ d ∈ range (m+1), (copies d : ℝ) * ∑ i ∈ range (m+1-d), f (i+d) i) =
        ∑ d ∈ range (m+1), ((copies d : ℝ) * (∑ i ∈ range (m-d), f (i+d) i) +
          (2 * f m (m-d) - if d = 0 then f m m else 0)) := by
      refine sum_congr rfl fun d hd => ?_
      have hd' : d ≤ m := Nat.le_of_lt_succ (mem_range.mp hd)
      rw [show m+1-d = (m-d)+1 by omega, sum_range_succ, Nat.sub_add_cancel hd']
      by_cases hz : d = 0
      · subst d
        simp [copies]
        ring
      · simp [copies, hz, mul_add]
    have href : (∑ d ∈ range (m+1), f m (m-d)) = ∑ i ∈ range (m+1), f m i :=
      sum_range_reflect (f m) (m+1)
    rw [hrow, ih, hstep, sum_add_distrib, sum_sub_distrib, ← mul_sum, href,
      sum_range_succ (fun d => (copies d : ℝ) * ∑ i ∈ range (m-d), f (i+d) i),
      sum_range_succ (f m)]
    simp
    ring

def parity (x i j : ℕ) : ℤ := if x.testBit i ^^ x.testBit j then -1 else 1

def lag (m x d : ℕ) : ℤ :=
  copies d * total (fun i => parity x i (i+d)) (m-d)

theorem score_eq {m : ℕ} [NeZero m] (x : ℕ) :
    4 * (((2*m : ℕ) : ℝ)^2 * Box.score (word m x)) =
    ∑ d ∈ range m, (lag m x d : ℝ) * coefficient m d := by
  rw [score_sum, sum_by_distance _ (term_symm m x), mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [lag, Int.cast_mul, total_eq, mul_assoc, sum_mul, ← mul_assoc, mul_comm 4,
    mul_assoc, mul_sum]
  apply congrArg ((copies d : ℝ) * ·)
  refine sum_congr rfl fun i _ => ?_
  simp only [term, parity, diff, coefficient, Nat.cast_add]
  rw [add_sub_cancel_left]
  cases x.testBit i ^^ x.testBit (i+d) <;> norm_num <;> ring

/-- Integer upper bound for the score after rescaling. Each lag uses one
dot product regardless of the number of pairs on the diagonal. -/
def upper (m x : ℕ) (t : Tables) : ℤ :=
  total (fun d => lag m x d * dot (2*m) d t + |lag m x d| * radius (2*m) d t) m

theorem upper_sound {m scale : ℕ} [NeZero m] {t : Tables}
    (h : tablesCheck (2*m) scale t = true) (x : ℕ) :
    (unit : ℝ)^2 * scale * (4 * (((2*m : ℕ) : ℝ)^2 * Box.score (word m x))) ≤
    (upper m x t : ℝ) := by
  rw [score_eq, mul_sum, upper, total_eq]
  refine sum_le_sum fun d _ => ?_
  have he := dot_error (NeZero.pos m) h d
  have hb := mul_le_mul_of_nonneg_left he (abs_nonneg (lag m x d : ℝ))
  rw [← abs_mul] at hb
  push_cast
  linarith only [neg_le_abs _ |>.trans hb]

/-- Scaled comparison against the rational threshold for the actual grid witness. -/
def Close (m scale : ℕ) (t : Tables) : Prop :=
  (upper m (balancedCode m) t : ℚ) <
  (unit : ℚ)^2 * scale * (4 * ((((2*m : ℕ) : ℚ)^2 * GridTrial.target (2*m)) + 299369/1000000))

instance (m scale : ℕ) (t : Tables) : Decidable (Close m scale t) := by
  unfold Close
  infer_instance

theorem gap_of_check {m scale : ℕ} [NeZero m] {t : Tables} (hs : 0 < scale)
    (ht : tablesCheck (2*m) scale t = true) (h : Close m scale t) :
    ((2*m : ℕ) : ℝ)^2 * (Box.score (Word.canonical m) - (GridTrial.target (2*m) : ℝ)) <
      0.299369 := by
  have hc := (Rat.cast_lt (K := ℝ)).mpr h
  simp only [Rat.cast_intCast, Rat.cast_natCast, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_add, Rat.cast_ofNat] at hc
  have hb := (upper_sound ht (balancedCode m)).trans_lt hc
  rw [word_balancedCode] at hb
  have hu : 0 < (unit : ℝ)^2 * scale := by unfold unit; positivity
  have h' := (mul_lt_mul_iff_right₀ hu).mp hb
  linarith only [h']

end Erdos1045.GridModel
