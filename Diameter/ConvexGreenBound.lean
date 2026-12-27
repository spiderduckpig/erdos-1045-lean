module

public import Diameter.ConvexGreen

@[expose] public section

noncomputable section

namespace Erdos1045

open Finset

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

theorem voltageLoad_sub {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (f g : ι → ℝ) (i : ι) :
    voltageLoad K (f - g) i = voltageLoad K f i - voltageLoad K g i := by
  simp only [voltageLoad, Pi.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

omit [NeZero n] in
theorem inverseSquare_energy_nonneg (z : Fin n → ℂ) (y : Fin n → ℝ) :
    0 ≤ ∑ i, y i * voltageLoad (inverseSquare z) y i := by
  have h : 0 ≤ ∑ i, ∑ j, inverseSquare z i j * (y i - y j) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)
  rw [voltageLoad_energy (inverseSquare_symm z)] at h
  linarith only [h]

omit [NeZero n] in
theorem inverseSquare_load_of_energy_le {y : Fin n → ℝ}
    (h : (∑ i, y i * voltageLoad (inverseSquare z) y i) ≤ 0) (i : Fin n) :
    voltageLoad (inverseSquare z) y i = 0 := by
  have hn (a b : Fin n) : 0 ≤ inverseSquare z a b * (y a - y b) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)
  have he := voltageLoad_energy (inverseSquare_symm z) y
  rw [le_antisymm h (inverseSquare_energy_nonneg z y), mul_zero] at he
  have hrow := (sum_eq_zero_iff_of_nonneg
    (fun a _ => sum_nonneg fun b _ => hn a b)).mp he i (mem_univ i)
  apply sum_eq_zero
  intro j hj
  have ht := (sum_eq_zero_iff_of_nonneg (fun b _ => hn i b)).mp hrow j hj
  rcases mul_eq_zero.mp ht with h0 | h0
  · rw [h0, zero_mul]
  · rw [sq_eq_zero_iff.mp h0, mul_zero]

namespace BoundaryGreen

variable {F : Fin n → Fin n → ℝ}

/-- Superpose the potentials for the adjacent injections. -/
def response (F : Fin n → Fin n → ℝ) (H : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i, H i * F i j

theorem response_pair (h : BoundaryGreen z F) (H y : Fin n → ℝ) :
    ∑ j, response F H j * voltageLoad (inverseSquare z) y j =
      ∑ i, H i * (y i - y (i - 1)) := by
  simp only [response, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← h.pair y i, mul_sum]
  exact sum_congr rfl fun j _ => mul_assoc _ _ _

theorem response_energy (h : BoundaryGreen z F) (H : Fin n → ℝ) :
    (∑ j, response F H j * voltageLoad (inverseSquare z) (response F H) j) =
      ∑ i, ∑ j, green F i j * H i * H j := by
  rw [h.response_pair]
  simp only [response, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [h.symm i j, green]
  ring

theorem response_load (h : BoundaryGreen z F) (H : Fin n → ℝ) (i : Fin n) :
    voltageLoad (inverseSquare z) (response F H) i = H i - H (i + 1) := by
  have he : voltageLoad (inverseSquare z) (response F H) i = ∑ j, H j * unitLoad j i := by
    simp only [voltageLoad, response, ← sum_sub_distrib, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← h.load j i, voltageLoad, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [he]
  simp [unitLoad, eq_sub_iff_add_eq, mul_sub, sum_sub_distrib]

theorem remainder (h : BoundaryGreen z F) (H y : Fin n → ℝ) :
    (∑ i, (response F H - y) i * voltageLoad (inverseSquare z) (response F H - y) i) =
      (∑ i, ∑ j, green F i j * H i * H j) -
        2 * (∑ i, H i * (y i - y (i - 1))) + ∑ i, y i * voltageLoad (inverseSquare z) y i := by
  simp only [voltageLoad_sub, Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib]
  rw [voltageLoad_symm (inverseSquare_symm z) y (response F H), h.response_energy,
    h.response_pair]
  simp only [mul_sub, sum_sub_distrib]
  ring

/-- Dirichlet comparison with any trial voltage. -/
theorem bound (h : BoundaryGreen z F) (H y : Fin n → ℝ) :
    2 * (∑ i, H i * (y i - y (i - 1))) - (∑ i, y i * voltageLoad (inverseSquare z) y i) ≤
      ∑ i, ∑ j, green F i j * H i * H j := by
  have he := inverseSquare_energy_nonneg z (response F H - y)
  rw [h.remainder] at he
  linarith only [he]

theorem load_of_bound_eq (h : BoundaryGreen z F) {H y : Fin n → ℝ}
    (he : (∑ i, ∑ j, green F i j * H i * H j) ≤
      2 * (∑ i, H i * (y i - y (i - 1))) - (∑ i, y i * voltageLoad (inverseSquare z) y i))
    (i : Fin n) :
    voltageLoad (inverseSquare z) y i = H i - H (i + 1) := by
  have hr : (∑ j, (response F H - y) j * voltageLoad (inverseSquare z) (response F H - y) j)
      ≤ 0 := by
    rw [h.remainder]
    linarith only [he]
  have ht := inverseSquare_load_of_energy_le hr i
  rw [voltageLoad_sub, h.response_load] at ht
  exact (sub_eq_zero.mp ht).symm

end BoundaryGreen

end Erdos1045
