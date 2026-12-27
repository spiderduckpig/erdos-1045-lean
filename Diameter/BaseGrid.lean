module

public import Diameter.BaseGridRounding
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Certified rational enclosures at every order

For d = n(n-1), rounding a normalized maximizer gives a rational lower bound
with error at most 4d·2^d/(k+3). This applies even if a pair of points collides
after rounding. No positive minimum separation is needed.
-/

@[expose] public section

namespace Erdos1045

open Finset Filter Topology

variable {n k : ℕ}

theorem Grid.prod_error {ι : Type*} (s : Finset ι) {a b : ι → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 2) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 2)
    (he : ∀ i, a i - b i ≤ 2 * δ) :
    (∏ i ∈ s, a i) - (∏ i ∈ s, b i) ≤ (s.card : ℝ) * 2 ^ s.card * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp : 0 ≤ ∏ j ∈ s, a j := prod_nonneg fun j _ => (ha j).1
    have hu : (∏ j ∈ s, a j) ≤ 2 ^ s.card :=
      (prod_le_prod₀ (fun j _ => (ha j).1) (fun j _ => (ha j).2)).trans_eq (prod_const _)
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_succ, pow_succ]
    calc
      _ = (a i - b i) * (∏ j ∈ s, a j) +
          b i * ((∏ j ∈ s, a j) - (∏ j ∈ s, b j)) := by ring
      _ ≤ 2 * δ * 2 ^ s.card + 2 * ((s.card : ℝ) * 2 ^ s.card * δ) := by
        exact add_le_add (mul_le_mul (he i) hu hp (by positivity))
          ((mul_le_mul_of_nonneg_left ih (hb i).1).trans
            (mul_le_mul_of_nonneg_right (hb i).2 (by positivity)))
      _ = _ := by ring

theorem Δ_sub_le_of_dist_sub_le {z w : Fin n → ℂ} (hz : Feasible z) (hw : Feasible w)
    {δ : ℝ} (hδ : 0 ≤ δ) (he : ∀ i j, ‖z i - z j‖ - ‖w i - w j‖ ≤ 2 * δ) :
    Δ z - Δ w ≤ ((n * (n - 1) : ℕ) : ℝ) * 2 ^ (n * (n - 1)) * δ := by
  rw [Δ_eq_prod_offDiag, Δ_eq_prod_offDiag]
  have h := Grid.prod_error (univ : Finset (Fin n)).offDiag
    (a := fun p => ‖z p.1 - z p.2‖) (b := fun p => ‖w p.1 - w p.2‖) hδ
    (fun p => ⟨norm_nonneg _, hz _ _⟩) (fun p => ⟨norm_nonneg _, hw _ _⟩)
    (fun p => he p.1 p.2)
  simpa only [offDiag_card, card_univ, Fintype.card_fin, Nat.mul_sub_one] using h

def gridCoefficient (n : ℕ) : ℕ := n * (n - 1) * 2 ^ (n * (n - 1)) * 4

def gridError (n k : ℕ) : ℚ := (gridCoefficient n : ℚ) / ((k : ℚ) + 3)

def gridConstant (n : ℕ) : ℕ := gridCoefficient n * (2 * 2 ^ (n * (n - 1)))

theorem gridError_cast (n k : ℕ) :
    (gridError n k : ℝ) = (gridCoefficient n : ℝ) / ((k : ℝ) + 3) := by
  simp [gridError]

theorem gridError_nonneg (n k : ℕ) : 0 ≤ (gridError n k : ℝ) := by
  rw [gridError_cast]
  positivity

/-- Every feasible configuration has a grid competitor within the claimed loss. -/
theorem Grid.exists_competitor (k : ℕ) {z : Fin n → ℂ} (hz : Feasible z) :
    ∃ p : Fin n → Point k, Feasible (site ∘ p) ∧
      Δ z - Δ (site ∘ p) ≤ (gridError n k : ℝ) := by
  obtain ⟨c, hc⟩ := hz.exists_center
  obtain ⟨p, hp, he⟩ := exists_feasible k (hz.sub c) hc
  refine ⟨p, hp, ?_⟩
  have h := Δ_sub_le_of_dist_sub_le (hz.sub c) hp (by positivity) he
  rw [Δ_sub] at h
  refine h.trans_eq ?_
  rw [gridError_cast, gridCoefficient]
  push_cast
  ring

theorem M_le_gridLower_add (n k : ℕ) :
    M n ≤ (gridLower n k : ℝ) + (gridError n k : ℝ) := by
  apply M_le
  intro z hz
  obtain ⟨p, hp, he⟩ := Grid.exists_competitor k hz
  exact (sub_le_iff_le_add'.mp he).trans (add_le_add_left (Grid.Δ_le_gridLower p hp) _)

theorem gridLower_error (n k : ℕ) :
    |(gridLower n k : ℝ) - M n| ≤ (gridError n k : ℝ) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (gridLower_le_M n k)), neg_sub]
  exact sub_le_iff_le_add'.mpr (M_le_gridLower_add n k)

theorem gridLowerSq_error (n k : ℕ) :
    |(gridLowerSq n k : ℝ) - (M n) ^ 2| ≤ (gridConstant n : ℝ) / ((k : ℝ) + 1) := by
  have he := sub_le_iff_le_add'.mpr (M_le_gridLower_add n k)
  have hu : M n + (gridLower n k : ℝ) ≤ 2 * 2 ^ (n * (n - 1)) := by
    rw [two_mul]
    exact add_le_add (M_le_two_pow n) ((gridLower_le_M n k).trans (M_le_two_pow n))
  calc
    _ = (M n - (gridLower n k : ℝ)) * (M n + (gridLower n k : ℝ)) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (gridLowerSq_le n k)), neg_sub,
        gridLowerSq, Rat.cast_pow]
      ring
    _ ≤ (gridError n k : ℝ) * (2 * 2 ^ (n * (n - 1))) :=
      mul_le_mul he hu (add_nonneg (M_pos n).le (gridLower_nonneg n k)) (gridError_nonneg n k)
    _ = (gridConstant n : ℝ) / ((k : ℝ) + 3) := by
      rw [gridError_cast, gridConstant]
      push_cast
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)

theorem exists_gridError_lt (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, (gridError n k : ℝ) < ε := by
  refine ⟨⌊(gridCoefficient n : ℝ) / ε⌋₊, ?_⟩
  rw [gridError_cast, div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ hε]
  linarith [Nat.lt_floor_add_one ((gridCoefficient n : ℝ) / ε)]

/-- A computable index for any positive rational tolerance. -/
def gridPrecision (n : ℕ) (ε : ℚ) : ℕ := ⌊(gridCoefficient n : ℚ) / ε⌋₊

theorem gridError_lt_precision (n : ℕ) {ε : ℚ} (hε : 0 < ε)
    (hk : gridPrecision n ε ≤ k) : gridError n k < ε := by
  rw [gridError, div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ hε]
  have h : (⌊(gridCoefficient n : ℚ) / ε⌋₊ : ℚ) ≤ (k : ℚ) := Nat.cast_le.mpr hk
  linarith [Nat.lt_floor_add_one ((gridCoefficient n : ℚ) / ε)]

theorem tendsto_gridError (n : ℕ) :
    Tendsto (fun k => (gridError n k : ℝ)) atTop (𝓝 0) := by
  simp only [gridError_cast]
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ (3 : ℝ) tendsto_natCast_atTop_atTop)

theorem tendsto_gridLower (n : ℕ) :
    Tendsto (fun k => (gridLower n k : ℝ)) atTop (𝓝 (M n)) := by
  have h := (tendsto_const_nhds (x := M n)).sub (tendsto_gridError n)
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun k => sub_le_iff_le_add.mpr (M_le_gridLower_add n k)) (gridLower_le_M n)

theorem tendsto_gridLowerSq (n : ℕ) :
    Tendsto (fun k => (gridLowerSq n k : ℝ)) atTop (𝓝 ((M n) ^ 2)) := by
  simpa only [gridLowerSq, Rat.cast_pow] using (tendsto_gridLower n).pow 2

end Erdos1045
