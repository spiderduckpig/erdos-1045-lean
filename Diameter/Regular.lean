module

public import Diameter.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Regular polygons and ordered distance products

The product of the differences from any fixed vertex is obtained by rotating the
polygon to put that vertex at one. The longest chords span exactly ⌊n/2⌋ steps.
-/

@[expose] public section

noncomputable section

namespace Erdos1045

open Finset
open scoped Real

variable {n : ℕ}

/-- A primitive root of unity for a positive order. -/
def regularRoot (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

/-- The regular polygon with circumradius one, listed counterclockwise. -/
def regular (n : ℕ) (i : Fin n) : ℂ := regularRoot n ^ i.val

/-- The regular polygon scaled to diameter two for odd orders at least three. -/
def oddRegular (n : ℕ) (i : Fin n) : ℂ :=
  ((Real.cos (Real.pi / (2 * n)))⁻¹ : ℝ) * regular n i

theorem regularRoot_primitive (hn : n ≠ 0) : IsPrimitiveRoot (regularRoot n) n :=
  Complex.isPrimitiveRoot_exp n hn

theorem regularRoot_pow (hn : n ≠ 0) : regularRoot n ^ n = 1 :=
  (regularRoot_primitive hn).pow_eq_one

theorem regular_pow (i : Fin n) : regular n i ^ n = 1 := by
  rw [regular, ← pow_mul, Nat.mul_comm, pow_mul, regularRoot_pow i.pos.ne', one_pow]

theorem norm_regular (i : Fin n) : ‖regular n i‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (regular_pow i) i.pos.ne'

theorem regular_zero (n : ℕ) [NeZero n] : regular n 0 = 1 := by
  rw [regular, Fin.val_zero, pow_zero]

theorem regular_injective (n : ℕ) : Function.Injective (regular n) := by
  intro i j hij
  exact Fin.ext ((regularRoot_primitive i.pos.ne').pow_inj i.isLt j.isLt hij)

theorem regular_add [NeZero n] (i j : Fin n) :
    regular n (i + j) = regular n i * regular n j := by
  simp only [regular, Fin.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ (regularRoot_pow (NeZero.ne n))).symm

theorem regular_feasible (n : ℕ) : Feasible (regular n) := by
  intro i j
  exact (norm_sub_le _ _).trans (by rw [norm_regular, norm_regular]; norm_num)

/-- The product at the vertex one, written with the diagonal removed. -/
theorem prod_one_sub_regular (n : ℕ) [NeZero n] :
    ∏ j ∈ univ.erase (0 : Fin n), (1 - regular n j) = (n : ℂ) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [Fin.univ_succ, erase_cons, prod_map, Nat.cast_succ]
    have h := (regularRoot_primitive (Nat.succ_ne_zero n)).prod_one_sub_pow_eq_order
    rw [Finset.prod_range] at h
    exact h

/-- The full complex product at each vertex, including its phase. -/
theorem prod_regular_sub (i : Fin n) :
    ∏ j ∈ univ.erase i, (regular n i - regular n j) =
      regular n i ^ (n - 1) * (n : ℂ) := by
  let : NeZero n := ⟨i.pos.ne'⟩
  calc
    _ = ∏ j ∈ univ.erase (0 : Fin n), regular n i * (1 - regular n j) := by
      symm
      refine Finset.prod_equiv (Equiv.addLeft i) (by simp) ?_
      intro j _
      change _ = regular n i - regular n (i + j)
      rw [regular_add, mul_sub, mul_one]
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ _), card_univ,
        Fintype.card_fin, prod_one_sub_regular]

theorem prod_norm_regular_sub (i : Fin n) :
    ∏ j ∈ univ.erase i, ‖regular n i - regular n j‖ = (n : ℝ) := by
  rw [← norm_prod, prod_regular_sub, norm_mul, norm_pow, norm_regular, one_pow,
    one_mul, Complex.norm_natCast]

theorem Δ_regular (n : ℕ) : Δ (regular n) = (n : ℝ) ^ n := by
  simp only [Δ, prod_norm_regular_sub, prod_const, card_univ, Fintype.card_fin]

theorem Δ_scaled_regular (n : ℕ) (c : ℂ) :
    Δ (fun i => c * regular n i) = ‖c‖ ^ (n * (n - 1)) * (n : ℝ) ^ n := by
  simp only [Δ, ← mul_sub, norm_mul, prod_mul_distrib, prod_norm_regular_sub,
    prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, ← pow_mul]
  rw [Nat.mul_comm (n - 1) n]

theorem regular_eq_exp (i : Fin n) :
    regular n i = Complex.exp (Complex.I * ((2 * π * i.val / n : ℝ) : ℂ)) := by
  rw [regular, regularRoot, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem norm_regular_sub_one (i : Fin n) :
    ‖regular n i - 1‖ = 2 * Real.sin (π * i.val / n) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast i.pos
  have hle : π * (i.val : ℝ) / n ≤ π :=
    (div_le_iff₀ hn).2 (mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt.le) Real.pi_pos.le)
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hle
  rw [regular_eq_exp, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * π * (i.val : ℝ) / n / 2 = π * i.val / n by ring,
    Real.norm_of_nonneg (mul_nonneg zero_le_two hs)]

theorem norm_regular_sub [NeZero n] (i j : Fin n) :
    ‖regular n i - regular n j‖ = 2 * Real.sin (π * (i - j).val / n) := by
  rw [← norm_regular_sub_one (i - j)]
  have h : regular n i - regular n j = (regular n (i - j) - 1) * regular n j := by
    rw [sub_mul, one_mul, ← regular_add, sub_add_cancel]
  rw [h, norm_mul, norm_regular, mul_one]

/-- Diameter of the polygon of circumradius one. -/
def regularDiameter (n : ℕ) : ℝ :=
  2 * Real.sin (π * ((n / 2 : ℕ) : ℝ) / n)

theorem norm_regular_sub_short [NeZero n] (i j : Fin n) :
    ‖regular n i - regular n j‖ =
      2 * Real.sin (π * (min (i - j).val (n - (i - j).val) : ℕ) / n) := by
  rw [norm_regular_sub]
  let k := (i - j).val
  change 2 * Real.sin (π * k / n) = 2 * Real.sin (π * (min k (n - k) : ℕ) / n)
  rcases le_total k (n - k) with h | h
  · rw [min_eq_left h]
  · have hk : k ≤ n := (i - j).isLt.le
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
    rw [min_eq_right h, Nat.cast_sub hk,
      show π * ((n : ℝ) - k) / n = π - π * k / n by field_simp,
      Real.sin_pi_sub]

private theorem regular_chord_lt {a b : ℕ} (hn : 0 < n) (hab : a < b) (hb : b ≤ n / 2) :
    2 * Real.sin (π * a / n) < 2 * Real.sin (π * b / n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply mul_lt_mul_of_pos_left _ zero_lt_two
  refine Real.sin_lt_sin_of_lt_of_le_pi_div_two ?_ ?_ ?_
  · exact (neg_nonpos.mpr Real.pi_div_two_pos.le).trans (by positivity)
  · have h : 2 * (b : ℝ) ≤ n := by exact_mod_cast (show 2 * b ≤ n by omega)
    apply (div_le_iff₀ hn').2
    linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  · exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (by exact_mod_cast hab) Real.pi_pos) hn'

theorem regular_chord_bound [NeZero n] (i j : Fin n) :
    ‖regular n i - regular n j‖ ≤ regularDiameter n ∧
      (‖regular n i - regular n j‖ = regularDiameter n ↔
        min (i - j).val (n - (i - j).val) = n / 2) := by
  rw [norm_regular_sub_short, regularDiameter]
  have h : min (i - j).val (n - (i - j).val) ≤ n / 2 := by omega
  rcases h.lt_or_eq with hlt | heq
  · have h' := regular_chord_lt i.pos hlt le_rfl
    exact ⟨h'.le, iff_of_false h'.ne hlt.ne⟩
  · rw [heq]
    exact ⟨le_rfl, iff_of_true rfl rfl⟩

theorem norm_regular_sub_le (i j : Fin n) :
    ‖regular n i - regular n j‖ ≤ regularDiameter n := by
  let : NeZero n := ⟨i.pos.ne'⟩
  exact (regular_chord_bound i j).1

theorem regularDiameter_attained (i : Fin n) :
    ∃ j, ‖regular n i - regular n j‖ = regularDiameter n := by
  let : NeZero n := ⟨i.pos.ne'⟩
  let k : Fin n := ⟨n / 2, by have := i.pos; omega⟩
  refine ⟨k + i, ?_⟩
  rw [norm_sub_rev, norm_regular_sub, add_sub_cancel_right]
  rfl

theorem regularDiameter_even (hn : 0 < n) (he : Even n) : regularDiameter n = 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he' := Nat.even_iff.mp he
  have h : 2 * ((n / 2 : ℕ) : ℝ) = n := by
    exact_mod_cast (show 2 * (n / 2) = n by omega)
  have ha : π * ((n / 2 : ℕ) : ℝ) / n = π / 2 := by
    rw [show ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 by linarith only [h]]
    field_simp
  rw [regularDiameter, ha, Real.sin_pi_div_two, mul_one]

theorem regularDiameter_odd (ho : Odd n) :
    regularDiameter n = 2 * Real.cos (π / (2 * n)) := by
  have ho' := Nat.odd_iff.mp ho
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h : 2 * ((n / 2 : ℕ) : ℝ) + 1 = n := by
    exact_mod_cast (show 2 * (n / 2) + 1 = n by omega)
  have ha : π * ((n / 2 : ℕ) : ℝ) / n = π / 2 - π / (2 * n) := by
    rw [show ((n / 2 : ℕ) : ℝ) = ((n : ℝ) - 1) / 2 by linarith only [h]]
    field_simp
  rw [regularDiameter, ha, Real.sin_pi_div_two_sub]

theorem regular_cos_pos (hn : 2 ≤ n) : 0 < Real.cos (π / (2 * n)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply Real.cos_pos_of_mem_Ioo
  exact ⟨lt_trans (neg_neg_of_pos Real.pi_div_two_pos) (by positivity),
    div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith)⟩

theorem norm_oddRegular_sub (hn : 3 ≤ n) (i j : Fin n) :
    ‖oddRegular n i - oddRegular n j‖ =
      ‖regular n i - regular n j‖ / Real.cos (π / (2 * n)) := by
  have hc := regular_cos_pos (n := n) (by omega)
  rw [oddRegular, oddRegular, ← mul_sub, norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hc.le),
    mul_comm, ← div_eq_mul_inv]

theorem oddRegular_injective (hn : 3 ≤ n) : Function.Injective (oddRegular n) := by
  have hc := regular_cos_pos (n := n) (by omega)
  intro i j hij
  apply regular_injective n
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hc.ne')) hij

theorem oddRegular_feasible (hn : 3 ≤ n) (ho : Odd n) : Feasible (oddRegular n) := by
  intro i j
  rw [norm_oddRegular_sub hn, div_le_iff₀ (regular_cos_pos (by omega))]
  exact (norm_regular_sub_le i j).trans_eq (regularDiameter_odd ho)

theorem regular_diameter_even (he : Even n) (i : Fin n) :
    ∃ j, ‖regular n i - regular n j‖ = 2 := by
  simpa only [regularDiameter_even i.pos he] using regularDiameter_attained i

theorem oddRegular_diameter (hn : 3 ≤ n) (ho : Odd n) (i : Fin n) :
    ∃ j, ‖oddRegular n i - oddRegular n j‖ = 2 := by
  obtain ⟨j, hj⟩ := regularDiameter_attained i
  refine ⟨j, ?_⟩
  rw [norm_oddRegular_sub hn, div_eq_iff (regular_cos_pos (by omega)).ne', hj,
    regularDiameter_odd ho]

theorem Δ_oddRegular (hn : 3 ≤ n) :
    Δ (oddRegular n) = Real.cos (π / (2 * n)) ^ (-((n : ℝ) * (n - 1))) * (n : ℝ) ^ n := by
  have hc := regular_cos_pos (n := n) (by omega)
  have he : (n : ℝ) * (n - 1) = ((n * (n - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  unfold oddRegular
  rw [Δ_scaled_regular, Complex.norm_of_nonneg (inv_nonneg.mpr hc.le),
    Real.rpow_neg_eq_inv_rpow, he, Real.rpow_natCast]

end Erdos1045
