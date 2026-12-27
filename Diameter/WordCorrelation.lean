module

public import Diameter.WordSymmetry
public import Diameter.Convex

/-!
# Strict orientation of the first Fourier coefficient

In positive boundary order the correlation with the regular polygon
has strictly greater norm than the correlation with its reflection.
The difference of squared norms is a sum of products of two determinants.
Each non-diagonal product on a half-period is strictly positive.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Word

open Finset
open scoped ComplexConjugate Real

/-- Unnormalized correlation with the positively oriented regular polygon. -/
def correlation {n : ℕ} (z : Fin n → ℂ) : ℂ :=
  ∑ i, z i * conj (regular n i)

/-- Unnormalized correlation with the reflected regular polygon. -/
def reflectedCorrelation {n : ℕ} (z : Fin n → ℂ) : ℂ :=
  ∑ i, z i * regular n i

theorem determinant_identity {ι : Type*} (s : Finset ι) (z w : ι → ℂ) :
    ‖∑ i ∈ s, z i * conj (w i)‖ ^ 2 = ‖∑ i ∈ s, z i * w i‖ ^ 2 +
      2 * ∑ i ∈ s, ∑ j ∈ s, planeDet (z i) (z j) * planeDet (w i) (w j) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
    sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [planeDet, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

def firstHalf (m : ℕ) : Finset (Fin (2 * m)) :=
  univ.filter (fun i => i.val < m)

variable {m : ℕ}

@[simp] theorem mem_firstHalf (i : Fin (2 * m)) : i ∈ firstHalf m ↔ i.val < m := by
  simp [firstHalf]

variable [NeZero m] {z : Fin (2 * m) → ℂ}

theorem sum_opposite {A : Type*} [AddCommMonoid A] (f : Fin (2 * m) → A) :
    ∑ i, f i = ∑ i ∈ firstHalf m, (f i + f (i + half m)) := by
  have h : (∑ i ∈ firstHalf m, f (i + half m)) = ∑ i ∈ (firstHalf m)ᶜ, f i := by
    refine sum_equiv (Equiv.addRight (half m)) (fun i => ?_) (fun _ _ => rfl)
    change i ∈ firstHalf m ↔ i + half m ∈ (firstHalf m)ᶜ
    rw [mem_compl, mem_firstHalf, mem_firstHalf, val_add_half]
    split <;> omega
  rw [sum_add_distrib, h, sum_add_sum_compl]

@[simp] theorem regular_half (m : ℕ) [NeZero m] : regular (2 * m) (half m) = -1 := by
  have h : regular (2 * m) (half m) * regular (2 * m) (half m) = 1 * 1 := by
    rw [← regular_add, half_add_half, regular_zero, one_mul]
  rcases mul_self_eq_mul_self_iff.mp h with he | he
  · rw [← regular_zero (2 * m)] at he
    exact (half_ne_zero m (regular_injective _ he)).elim
  · exact he

@[simp] theorem regular_add_half (i : Fin (2 * m)) :
    regular (2 * m) (i + half m) = - regular (2 * m) i := by
  rw [regular_add, regular_half, mul_neg_one]

theorem sum_regular_even (m : ℕ) [NeZero m] : ∑ i, regular (2 * m) i = 0 := by
  rw [sum_opposite]
  simp

/-- Oppositely indexed chord, with no scaling or centering. -/
def diagonal (z : Fin (2 * m) → ℂ) (i : Fin (2 * m)) := z i - z (i + half m)

theorem correlation_half (z : Fin (2 * m) → ℂ) :
    correlation z = ∑ i ∈ firstHalf m, diagonal z i * conj (regular (2 * m) i) := by
  rw [correlation, sum_opposite]
  refine sum_congr rfl fun i _ => ?_
  rw [regular_add_half, map_neg, diagonal]
  ring

theorem reflectedCorrelation_half (z : Fin (2 * m) → ℂ) :
    reflectedCorrelation z = ∑ i ∈ firstHalf m, diagonal z i * regular (2 * m) i := by
  rw [reflectedCorrelation, sum_opposite]
  refine sum_congr rfl fun i _ => ?_
  rw [regular_add_half, diagonal]
  ring

theorem det_diagonal_pos (ho : BoundaryOrder z) {i j : Fin (2 * m)}
    (hij : i < j) (hj : j ∈ firstHalf m) :
    0 < planeDet (diagonal z i) (diagonal z j) := by
  have hi : i.val < m := lt_trans hij (mem_firstHalf j |>.mp hj)
  have hj' : j.val < m := (mem_firstHalf j).mp hj
  have h₁ : j < i + half m := by rw [Fin.lt_def, val_add_half, ite_eq_left hi]; omega
  have h₂ : i + half m < j + half m := by
    rw [Fin.lt_def, val_add_half, val_add_half, ite_eq_left hi, ite_eq_left hj']; omega
  have he : planeDet (diagonal z i) (diagonal z j) =
      orient (z i) (z j) (z (i + half m)) +
      orient (z i) (z (i + half m)) (z (j + half m)) := by
    simp only [diagonal, orient, planeDet, Complex.sub_re, Complex.sub_im]
    ring
  rw [he]
  exact add_pos (ho hij h₁) (ho (hij.trans h₁) h₂)

theorem det_regular_pos {i j : Fin (2 * m)} (hij : i < j) (hj : j ∈ firstHalf m) :
    0 < planeDet (regular (2 * m) i) (regular (2 * m) j) := by
  have hj' := (mem_firstHalf j).mp hj
  have hdiff := Fin.sub_val_of_le hij.le
  have hpos : 0 < (j - i).val := by omega
  have hlt : 2 * ((j - i).val : ℝ) < ((2 * m : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * (j - i).val < 2 * m by omega)
  have hn : 0 < ((2 * m : ℕ) : ℝ) := by exact_mod_cast i.pos
  rw [planeDet_eq_im, conj_regular, ← regular_add, add_comm, ← sub_eq_add_neg,
    regular_eq_exp, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ hn]
  linarith only [mul_lt_mul_of_pos_left hlt Real.pi_pos]

theorem sum_det_positive (hm : 2 ≤ m) (ho : BoundaryOrder z) :
    0 < ∑ i ∈ firstHalf m, ∑ j ∈ firstHalf m,
      planeDet (diagonal z i) (diagonal z j) *
        planeDet (regular (2 * m) i) (regular (2 * m) j) := by
  have hn (i : Fin (2 * m)) (hi : i ∈ firstHalf m)
      (j : Fin (2 * m)) (hj : j ∈ firstHalf m) :
      0 ≤ planeDet (diagonal z i) (diagonal z j) *
        planeDet (regular (2 * m) i) (regular (2 * m) j) := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact (mul_pos (det_diagonal_pos ho h hj) (det_regular_pos h hj)).le
    · simp [planeDet, mul_comm]
    · have he (x y : ℂ) : planeDet x y = -planeDet y x := by unfold planeDet; ring
      rw [he, he (regular _ i), neg_mul_neg]
      exact (mul_pos (det_diagonal_pos ho h hi) (det_regular_pos h hi)).le
  let i : Fin (2 * m) := ⟨0, by omega⟩
  let j : Fin (2 * m) := ⟨1, by omega⟩
  have hi : i ∈ firstHalf m := (mem_firstHalf i).mpr (by change 0 < m; omega)
  have hj : j ∈ firstHalf m := (mem_firstHalf j).mpr (by change 1 < m; omega)
  have hij : i < j := by change 0 < (1 : ℕ); decide
  exact sum_pos' (fun k hk => sum_nonneg (hn k hk))
    ⟨i, hi, sum_pos' (hn i hi) ⟨j, hj,
      mul_pos (det_diagonal_pos ho hij hj) (det_regular_pos hij hj)⟩⟩

/-- Even very thin convex polygons have a strictly preferred orientation. -/
theorem correlation_strict (hm : 2 ≤ m) (ho : BoundaryOrder z) :
    ‖reflectedCorrelation z‖ < ‖correlation z‖ := by
  have he := determinant_identity (firstHalf m) (diagonal z) (regular (2 * m))
  rw [← correlation_half, ← reflectedCorrelation_half] at he
  nlinarith only [he, sum_det_positive hm ho, norm_nonneg (correlation z),
    norm_nonneg (reflectedCorrelation z)]

theorem correlation_ne_zero (hm : 2 ≤ m) (ho : BoundaryOrder z) : correlation z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (correlation_strict hm ho))

end Erdos1045.Word
