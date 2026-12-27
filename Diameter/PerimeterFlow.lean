module

public import Diameter.Perimeter
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter

open Real Finset

/-- Positive offsets up to a half turn. -/
def layers (n : ℕ) := Icc 1 (n / 2)

theorem mem_layers {n k : ℕ} : k ∈ layers n ↔ 0 < k ∧ k ≤ n / 2 := mem_Icc

/-- Ordered splitting mass on a diagonal. -/
def supply (n : ℕ) (A : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ b ∈ layers n, ∑ l ∈ layers n, if b + l = k then A b l else 0

/-- Price of the incoming row at offset b. The factor two includes both children, even at ties. -/
def row (n : ℕ) (A : ℕ → ℕ → ℝ) (b : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ l ∈ layers n, 2 * A b l * sin (angle n b) * f l

/-- A nonnegative symmetric superposition of legal splits with sufficient outgoing mass. -/
structure Flow (n : ℕ) (A : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ b ∈ layers n, ∀ l ∈ layers n, 0 ≤ A b l
  support : ∀ b ∈ layers n, ∀ l ∈ layers n, A b l ≠ 0 → b + l ≤ n / 2
  symm : ∀ b ∈ layers n, ∀ l ∈ layers n, A b l = A l b
  capacity : ∀ k ∈ layers n, 2 ≤ k →
    weight n k + row n A k (fun l => cos (angle n l)) ≤ supply n A k * sin (angle n k)

variable {n : ℕ} {A : ℕ → ℕ → ℝ}

theorem Flow.sum_supply (h : Flow n A) (f : ℕ → ℝ) :
    ∑ k ∈ layers n, supply n A k * f k =
    ∑ b ∈ layers n, ∑ l ∈ layers n, A b l * f (b + l) := by
  unfold supply
  simp_rw [Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  by_cases hA : A b l = 0
  · simp [hA]
  have hk : b + l ∈ layers n := mem_layers.mpr
    ⟨Nat.add_pos_left (mem_layers.mp hb).1 l, h.support b hb l hl hA⟩
  simp_rw [ite_mul, zero_mul]
  exact sum_ite_eq_of_mem _ _ _ hk

theorem Flow.sum_both (h : Flow n A) (f : ℕ → ℕ → ℝ) :
    (∑ b ∈ layers n, ∑ l ∈ layers n, A b l * (f b l + f l b)) =
    ∑ b ∈ layers n, ∑ l ∈ layers n, 2 * A b l * f b l := by
  have he : (∑ b ∈ layers n, ∑ l ∈ layers n, A b l * f l b) =
      ∑ b ∈ layers n, ∑ l ∈ layers n, A b l * f b l := by
    rw [sum_comm]
    exact sum_congr rfl fun b hb => sum_congr rfl fun l hl => by rw [h.symm l hl b hb]
  simp_rw [mul_add, sum_add_distrib, he, ← two_mul, Finset.mul_sum, ← mul_assoc]

/-- The weighted flow bound. Only the upper capacity inequalities are needed, since the
    transferred quantities are nonnegative. The row functions may depend on both offsets. -/
theorem Flow.transfer (h : Flow n A) (e W : ℕ → ℝ) (P : ℕ → ℕ → ℝ)
    (he : ∀ k ∈ layers n, 0 ≤ e k) (he' : AntitoneOn e (layers n : Set ℕ))
    (hW : ∀ k ∈ layers n, 0 ≤ W k) (h₁ : W 1 = 0)
    (hP : ∀ b ∈ layers n, ∀ l ∈ layers n, b + l ≤ n / 2 →
      0 ≤ sin (angle n b) * (cos (angle n l) * W b + P b l))
    (hsplit : ∀ b ∈ layers n, ∀ l ∈ layers n, b + l ≤ n / 2 →
      sin (angle n (b + l)) * W (b + l) ≤
      sin (angle n b) * (cos (angle n l) * W b + P b l) +
      sin (angle n l) * (cos (angle n b) * W l + P l b)) :
    ∑ k ∈ layers n, e k * weight n k * W k ≤ ∑ k ∈ layers n, e k * row n A k (P k) := by
  let parent (k : ℕ) := e k * (sin (angle n k) * W k)
  let child (b l : ℕ) := e b * (sin (angle n b) * (cos (angle n l) * W b + P b l))
  let incoming (k : ℕ) := e k * row n A k (fun l => cos (angle n l)) * W k
  have hsource : (∑ k ∈ layers n, e k * weight n k * W k) +
      (∑ k ∈ layers n, incoming k) ≤ ∑ k ∈ layers n, supply n A k * parent k := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun k hk => ?_
    dsimp only [incoming, parent]
    by_cases hk' : k = 1
    · simp [hk', h₁]
    have hk₁ := (mem_layers.mp hk).1
    have hcap := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.capacity k hk (by omega)) (he k hk)) (hW k hk)
    linarith
  have hstep : (∑ k ∈ layers n, supply n A k * parent k) ≤
      ∑ b ∈ layers n, ∑ l ∈ layers n, A b l * (child b l + child l b) := by
    rw [h.sum_supply]
    refine sum_le_sum fun b hb => sum_le_sum fun l hl => ?_
    by_cases hA : A b l = 0
    · simp [hA]
    have hk := h.support b hb l hl hA
    have hbl : b + l ∈ layers n :=
      mem_layers.mpr ⟨Nat.add_pos_left (mem_layers.mp hb).1 l, hk⟩
    apply mul_le_mul_of_nonneg_left _ (h.nonneg b hb l hl)
    refine (mul_le_mul_of_nonneg_left (hsplit b hb l hl hk) (he _ hbl)).trans ?_
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (he' hb hbl (Nat.le_add_right _ _)) (hP b hb l hl hk))
      (mul_le_mul_of_nonneg_right (he' hl hbl (Nat.le_add_left _ _))
        (hP l hl b hb (by omega)))
  have htarget : (∑ b ∈ layers n, ∑ l ∈ layers n, A b l * (child b l + child l b)) =
      (∑ k ∈ layers n, e k * row n A k (P k)) + (∑ k ∈ layers n, incoming k) := by
    rw [h.sum_both, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    unfold incoming row child
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  exact le_of_add_le_add_right (hsource.trans (hstep.trans_eq htarget))

end Erdos1045.Perimeter
