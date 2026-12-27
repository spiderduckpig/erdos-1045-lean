module

public import Diameter.StationaryRoot
public import Diameter.MatrixCheck
public import Mathlib.Data.Fintype.EquivFin

/-! # Integer tests for a rounded preconditioner and an enclosed Jacobian -/

@[expose] public section

noncomputable section

open Matrix
open Erdos1045.SecantMatrix (allRows allRows_sound sumZ sumZ_eq)

namespace Erdos1045.Stationary

/-- Interleaved Cartesian coordinates followed by contacts and gauges. -/
def number {n : ℕ} : Idx n → ℕ
  | .inl (i,b) => 2*i.val + (if b then 1 else 0)
  | .inr (.inl k) => 2*n + k.val
  | .inr (.inr k) => 3*n + k.val

def index {n : ℕ} (i : Idx n) : Fin (3*n+3) :=
  ⟨number i, by rcases i with ⟨i,b⟩ | (k | k) <;> simp only [number] <;> (try split_ifs) <;> omega⟩

theorem index_injective (n : ℕ) : Function.Injective (index (n := n)) := by
  intro i j h
  have hv : number i = number j := congrArg Fin.val h
  rcases i with ⟨i,b⟩ | (i | i) <;> rcases j with ⟨j,c⟩ | (j | j) <;>
    simp only [number] at hv <;> try split_ifs at hv
  all_goals simp_all
  all_goals omega

def ordering (n : ℕ) : Idx n ≃ Fin (3*n+3) :=
  Equiv.ofBijective index <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨index_injective n, by simp [Idx]; omega⟩

namespace Grid

abbrev Table := ℕ → ℕ → ℤ

/-- The preconditioner has entries on the `10⁻¹⁴` grid. -/
def inverse (n : ℕ) (a : Table) : Matrix (Idx n) (Idx n) ℝ :=
  Matrix.of fun i j => (a (number i) (number j) : ℝ) / 10^14

def dot (a b : Table) (d i j : ℕ) : ℤ := sumZ (fun k => a i k * b k j) d

def checkNorm (a : Table) (d : ℕ) : Bool :=
  allRows (fun i => decide (sumZ (fun j => |a i j|) d ≤ 10^24)) d

def checkDefect (a b : Table) (d : ℕ) : Bool :=
  allRows (fun i => allRows (fun j =>
    decide (|(if i = j then 10^33 else 0) - dot a b d i j| ≤ 10^28)) d) d

/-- An absolute enclosure to `10⁻¹⁵` around the matrix rounded on the finer grid. -/
def Encloses {n : ℕ} (b : Table) (J : Matrix (Idx n) (Idx n) ℝ) : Prop :=
  ∀ i j, |10^19 * J i j - (b (number i) (number j) : ℝ)| ≤ 10000

variable {n : ℕ} {a b : Table}

theorem norm_sum (h : checkNorm a (3*n+3) = true) (i : Idx n) :
    ∑ k : Idx n, |(a (number i) (number k) : ℝ)| ≤ 10^24 := by
  have hi : sumZ (fun k => |a (number i) k|) (3*n+3) ≤ 10^24 :=
    of_decide_eq_true (allRows_sound h _ (index i).isLt)
  rw [sumZ_eq] at hi
  rw [← Equiv.sum_comp (ordering n) (fun k => |a (number i) k.val|)] at hi
  change ∑ k : Idx n, |a (number i) (number k)| ≤ 10^24 at hi
  exact_mod_cast hi

theorem norm_bound (h : checkNorm a (3*n+3) = true) : RowBound (inverse n a) (10^10) := by
  intro i
  simp only [inverse, of_apply, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 10^14)]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv, div_le_iff₀ (by norm_num : (0:ℝ) < 10^14)]
  exact (norm_sum h i).trans (by norm_num)

theorem defect_entry (h : checkDefect a b (3*n+3) = true) (i j : Idx n) :
    |(if i = j then (10:ℝ)^33 else 0) -
      ∑ k : Idx n, (a (number i) (number k) : ℝ) * (b (number k) (number j) : ℝ)| ≤ 10^28 := by
  have hi : |(if number i = number j then (10:ℤ)^33 else 0) -
      dot a b (3*n+3) (number i) (number j)| ≤ 10^28 :=
    of_decide_eq_true (allRows_sound (allRows_sound h _ (index i).isLt) _ (index j).isLt)
  have he : number i = number j ↔ i = j := ⟨fun he => index_injective n (Fin.ext he), fun h => congrArg number h⟩
  simp only [he, dot, sumZ_eq] at hi
  rw [← Equiv.sum_comp (ordering n)
    (fun k => a (number i) k.val * b k.val (number j))] at hi
  change |(if i = j then (10:ℤ)^33 else 0) -
    ∑ k : Idx n, a (number i) (number k) * b (number k) (number j)| ≤ 10^28 at hi
  split_ifs at * <;> exact_mod_cast hi

theorem actual_entry {J : Matrix (Idx n) (Idx n) ℝ} (ha : checkNorm a (3*n+3) = true)
    (hd : checkDefect a b (3*n+3) = true) (hj : Encloses b J) (i j : Idx n) :
    |(1 - inverse n a * J) i j| ≤ 1/10000 := by
  let f := fun (k : Idx n) => (a (number i) (number k) : ℝ)
  let g := fun (k : Idx n) => (b (number k) (number j) : ℝ)
  have hvar : |∑ k : Idx n, f k * (10^19 * J k j - g k)| ≤ 10^24 * 10000 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun k => |f k| * 10000) ?_).trans ?_
    · intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hj k j) (abs_nonneg _)
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (norm_sum ha i) (by norm_num)
  have hid : 10^33 * (1 - inverse n a * J) i j =
      ((if i = j then (10:ℝ)^33 else 0) - ∑ k : Idx n, f k * g k) -
      ∑ k : Idx n, f k * (10^19 * J k j - g k) := by
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, mul_sub, Finset.mul_sum,
      sub_sub, ← Finset.sum_add_distrib]
    congr 1
    · split_ifs <;> norm_num
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [inverse, of_apply, f]
      ring
  have h := (abs_sub _ _).trans (add_le_add (defect_entry hd i j) hvar)
  rw [← hid, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 10^33)] at h
  linarith only [h]

theorem defect_bound {J : Matrix (Idx n) (Idx n) ℝ} (hn : n ≤ 126)
    (ha : checkNorm a (3*n+3) = true) (hd : checkDefect a b (3*n+3) = true)
    (hj : Encloses b J) : RowBound (1 - inverse n a * J) (1/10) := by
  intro i
  refine (Finset.sum_le_sum (fun j _ => actual_entry ha hd hj i j)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr (ordering n),
    Fintype.card_fin, nsmul_eq_mul]
  have : ((3*n+3 : ℕ) : ℝ) ≤ 381 := by exact_mod_cast (show 3*n+3 ≤ 381 by omega)
  linarith only [this]

/-- A rounded residual bound, independent of the signs in the preconditioner. -/
theorem rootTest {e : Edges n} {w : Fin n → ℂ} {c : State n} (hn : n ≤ 126)
    (ha : checkNorm a (3*n+3) = true) (hd : checkDefect a b (3*n+3) = true)
    (hj : Encloses b (jac e w c)) (hs : Separated c (21/1000))
    (hr : ‖kkt e w c‖ ≤ 1/10^35) : RootTest e w c (inverse n a) := by
  refine ⟨hn, hs, norm_bound ha, defect_bound hn ha hd hj, ?_⟩
  refine ((norm_bound ha).apply (by norm_num) _).trans ?_
  refine (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 10^10)).trans ?_
  norm_num [radius]

end Grid

end Erdos1045.Stationary
