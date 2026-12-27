module

public import Diameter.Defs
public import Diameter.BoxPolar
public import Diameter.OddCellIntegral

/-!
# Exact cell quadrature for a harmonic

Each site of the discrete list carries one cell of angular width 2π/n.
The integral of the cosine over the cell equals its value at the center
times the width and the sinc factor.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green.Cell

open Real MeasureTheory intervalIntegral Finset

/-- Left endpoint of the cell centered at site i. -/
def left (n i : ℕ) : ℝ := 2 * (π / n) * i - π / n

/-- Unnormalized integral of g against the list, constant on each cell. -/
def weighted {n : ℕ} (f : Fin n → ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ i, f i * ∫ t in left n i.val..left n (i.val+1), g t

/-- Cosine coefficient at a specified phase. -/
def response {n : ℕ} (f : Fin n → ℝ) (l : ℕ) (p : ℝ) : ℝ :=
  weighted f (fun t => cos ((l:ℝ)*t+p))

theorem left_le (n i : ℕ) : left n i ≤ left n (i+1) := by
  unfold left
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  linarith [show 0 ≤ π / n by positivity]

variable {n l : ℕ} [NeZero n]

theorem left_end (n : ℕ) [NeZero n] : left n n = left n 0 + 2*π := by
  have hn : (n:ℝ) ≠ 0 := NeZero.ne _
  unfold left
  rw [Nat.cast_zero]
  field_simp
  ring

theorem sinc_nonneg (hl : 0 < l) (hl' : l ≤ n) : 0 ≤ sinc n l := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  refine div_nonneg (sin_nonneg_of_mem_Icc ⟨?_, ?_⟩) ?_
  · unfold angle
    positivity
  · rw [angle, div_le_iff₀ hn, mul_comm π]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl') pi_pos.le
  · unfold angle
    positivity

theorem integral_cell (hl : 0 < l) (p : ℝ) (i : ℕ) :
    (∫ t in left n i..left n (i+1), cos ((l:ℝ)*t+p)) =
      (2*π/n) * sinc n l * cos (wave n l i+p) := by
  have hn : (n:ℝ) ≠ 0 := NeZero.ne _
  have hl' : (l:ℝ) ≠ 0 := by positivity
  have hu : (l:ℝ)*left n (i+1)+p = wave n l i+p + angle n l := by
    unfold left wave angle
    push_cast
    ring
  have hv : (l:ℝ)*left n i+p = wave n l i+p - angle n l := by
    unfold left wave angle
    push_cast
    ring
  rw [integral_comp_mul_add Real.cos hl' p, smul_eq_mul, integral_cos, hu, hv,
    sin_add, sin_sub, sinc]
  have he : 2*π/n = 2 * angle n l / l := by
    unfold angle
    field_simp
  have ha : angle n l ≠ 0 := by unfold angle; positivity
  rw [he]
  field_simp
  ring

theorem response_eq (f : Fin n → ℝ) (hl : 0 < l) :
    ∃ q : ℝ, ∀ p : ℝ, response f l p =
      (2*π) * (sinc n l * mode f l) * cos (p-q) := by
  have hn : (n:ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨q, hc, hs⟩ := polar f l
  refine ⟨q, fun p ↦ ?_⟩
  have h : response f l p = 2*π/n * sinc n l *
      ((∑ i, cos (wave n l i.val) * f i) * cos p -
       (∑ i, sin (wave n l i.val) * f i) * sin p) := by
    rw [response, weighted, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_cell hl, cos_add]
    ring
  rw [h, hc, hs, cos_sub, mode]
  field_simp
  ring

theorem response_peak (f : Fin n → ℝ) (hl : 0 < l) :
    ∃ p : ℝ, response f l p = 2*π * (sinc n l * mode f l) := by
  obtain ⟨q, hq⟩ := response_eq f hl
  exact ⟨q, by rw [hq, sub_self, cos_zero, mul_one]⟩

theorem response_one_lower (f : Fin n → ℝ) (p : ℝ) :
    -(2*π * (sinc n 1 * mode f 1)) ≤ response f 1 p := by
  obtain ⟨q, hq⟩ := response_eq f (by decide : 0 < 1)
  have hs := sinc_nonneg (by decide : 0 < 1) (NeZero.pos n)
  have hm : 0 ≤ mode f 1 := sqrt_nonneg _
  rw [hq]
  exact (by ring : -(2*π * (sinc n 1 * mode f 1)) =
    (2*π) * (sinc n 1 * mode f 1) * (-1)).trans_le
    (mul_le_mul_of_nonneg_left (neg_one_le_cos _) (by positivity))

end Erdos1045.Box.Green.Cell
