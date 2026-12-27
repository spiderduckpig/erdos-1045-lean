module

public import Diameter.PerimeterBoundary
public import Diameter.PerimeterFlow
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination
import Diameter.BuildAfterConeSector

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Real Perimeter

/-- A priced two-child split. Its coefficient will include the inverse
of the sine of the parent angle. -/
structure Split (n : ℕ) where
  a : ℕ
  b : ℕ
  pa : ℝ
  pb : ℝ
  left : 0 < a
  right : 0 < b
  top : a + b ≤ n / 2
  first : Simple (angle n a) pa
  second : Simple (angle n b) pb

variable {n : ℕ}

def atom (i : ℕ) (x : ℝ) (k : ℕ) := if k = i then x else 0

private theorem sum_atom {i : ℕ} (hi : i ∈ layers n) (x : ℝ) (f : ℕ → ℝ) :
    ∑ k ∈ layers n, atom i x k * f k = x * f i := by
  simp [atom, ite_mul, hi]

namespace Split

def debit (s : Split n) (k : ℕ) : ℝ :=
  atom (s.a + s.b) (sin (angle n (s.a + s.b))) k -
  atom s.a (sin (angle n s.a) * cos (angle n s.b)) k -
  atom s.b (sin (angle n s.b) * cos (angle n s.a)) k

def cost (s : Split n) (k : ℕ) : ℝ :=
  atom s.a (sin (angle n s.a) * s.pb) k + atom s.b (sin (angle n s.b) * s.pa) k

theorem apply [NeZero n] (s : Split n) {z : Fin n → ℂ} (ho : BoundaryOrder z)
    (hz : Function.Injective z) (c : ℝ) :
    ∑ k ∈ layers n, s.debit k * (Y z 1 k + c) ≤ ∑ k ∈ layers n, s.cost k * V z 1 k := by
  have ha := s.left
  have hb := s.right
  have hk := s.top
  have ha' : s.a ∈ layers n := mem_Icc.mpr ⟨ha, by omega⟩
  have hb' : s.b ∈ layers n := mem_Icc.mpr ⟨hb, by omega⟩
  have hk' : s.a + s.b ∈ layers n := mem_Icc.mpr ⟨by omega, hk⟩
  simp only [debit, cost, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib,
    sum_atom ha', sum_atom hb', sum_atom hk']
  have hsin : sin (angle n (s.a + s.b)) =
      sin (angle n s.a) * cos (angle n s.b) + cos (angle n s.a) * sin (angle n s.b) := by
    rw [angle_add, sin_add]
  have h := cone_split ho hz (R := 1) zero_lt_one ha hb hk s.first s.second
  linear_combination h + c * hsin

end Split

/-- A routing certificate is independent of the actual site locations.
Only the net coefficients off the first layer need to agree exactly. -/
structure Routing (n : ℕ) (w Q : ℕ → ℝ) (ι : Type*) [Fintype ι] where
  split : ι → Split n
  mass : ι → ℝ
  pos : ∀ j, 0 ≤ mass j
  balance : ∀ k ∈ layers n, k ≠ 1 → ∑ j, mass j * (split j).debit k = w k
  charge : ∀ k ∈ layers n, ∑ j, mass j * (split j).cost k ≤ Q k

variable {ι : Type*} [Fintype ι] {Q w : ℕ → ℝ}

private theorem swap (m : ι → ℝ) (a : ι → ℕ → ℝ) (f : ℕ → ℝ) :
    ∑ j, m j * (∑ k ∈ layers n, a j k * f k) =
    ∑ k ∈ layers n, (∑ j, m j * a j k) * f k := by
  simp only [mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

/-- Simultaneous transfer to the first layer. Taking c = 0 yields the
prefix inequality. Taking c = D/n yields the angular-error transfer. -/
theorem Routing.transfer [NeZero n] (g : Routing n w Q ι)
    {z : Fin n → ℂ} (ho : BoundaryOrder z) (hz : Function.Injective z) (c : ℝ) :
    ∑ k ∈ layers n, w k * (Y z 1 k + c) ≤
      (∑ k ∈ layers n, w k) * (Y z 1 1 + c) + ∑ k ∈ layers n, Q k * V z 1 k := by
  have hs := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left ((g.split j).apply ho hz (-Y z 1 1)) (g.pos j)
  rw [swap g.mass (fun j => (g.split j).debit), swap g.mass (fun j => (g.split j).cost)] at hs
  have hleft : ∑ k ∈ layers n, (∑ j, g.mass j * (g.split j).debit k) * (Y z 1 k + -Y z 1 1) =
      ∑ k ∈ layers n, w k * ((Y z 1 k + c) - (Y z 1 1 + c)) := by
    refine sum_congr rfl fun k hk => ?_
    by_cases h : k = 1
    · simp [h]
    rw [g.balance k hk h]
    ring
  rw [hleft] at hs
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hs
  apply sub_le_iff_le_add'.mp
  refine hs.trans (sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (g.charge k hk) ?_)
  exact V_nonneg hz zero_lt_one (mem_Icc.mp hk).1 (mem_Icc.mp hk).2

end Erdos1045.Cone
