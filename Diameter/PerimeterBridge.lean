module

public import Diameter.PerimeterBoundary
public import Diameter.PerimeterFlow

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter

open Real Finset

/-- Normalization of the sine-weighted split law. -/
def splitZ (n k : ℕ) : ℝ :=
  ∑ j ∈ Ico 1 k, sin (angle n j) * sin (angle n (k-j))

/-- Incoming mass, without the factor from the receiving chord. -/
def prefixU (n r : ℕ) (β : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Ioc j r, β k * sin (angle n (k-j)) * cos (angle n (k-j))

def prefixCost (n r : ℕ) (β p : ℕ → ℝ) (j : ℕ) : ℝ :=
  sin (angle n j) ^ 2 * ∑ k ∈ Ioc j r, β k * sin (angle n (k-j)) ^ 2 * p (k-j)

/-- A prefix can be certified using upper bounds on the required mass.
    All parameters in this predicate depend only on the order and the weights. -/
structure Prefix (n r : ℕ) (ω β p : ℕ → ℝ) : Prop where
  weight_nonneg : ∀ j ∈ Icc 1 r, 0 ≤ ω j
  nonneg : ∀ k ∈ Icc 2 r, 0 ≤ β k
  simple : ∀ l ∈ Ico 1 r, Simple (angle n l) (sin (angle n l) * p l)
  capacity : ∀ k ∈ Icc 2 r, ω k + sin (angle n k) ^ 2 * prefixU n r β k ≤
    β k * sin (angle n k) * splitZ n k / 2

variable {n r b l k : ℕ} {ω β p : ℕ → ℝ}

theorem sum_reflect_split (f : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ Ico 1 k, f (k-j)) = ∑ j ∈ Ico 1 k, f j := by
  have h := sum_Ico_reflect f 1 (Nat.le_succ k)
  rw [show k + 1 - k = 1 by omega, show k + 1 - 1 = k by omega] at h
  exact h

theorem sum_prefix_swap (f : ℕ → ℕ → ℝ) (r : ℕ) :
    (∑ k ∈ Icc 1 r, ∑ j ∈ Ico 1 k, f j k) =
    ∑ j ∈ Icc 1 r, ∑ k ∈ Ioc j r, f j k := by
  have hi (j : ℕ) : Ioc j r = Ico (j+1) (r+1) := by
    ext k
    simp only [mem_Ioc, mem_Ico]
    omega
  have ho : Icc 1 r = Ico 1 (r + 1) := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  simp_rw [hi, ho]
  exact (sum_Ico_Ico_comm' 1 (r+1) f).symm

variable [NeZero n] {z : Fin n → ℂ} {R : ℝ}

/-- The centered length excess can be replaced by its positive part. -/
def excess (z : Fin n → ℂ) (R : ℝ) (j : ℕ) := max (Y z R j - Y z R 1) 0

theorem excess_nonneg (z : Fin n → ℂ) (R : ℝ) (j : ℕ) : 0 ≤ excess z R j :=
  le_max_right _ _

theorem split_excess (ho : BoundaryOrder z) (hz : Function.Injective z) (hR : 0 < R)
    (hb : 0 < b) (hl : 0 < l) (hk : b + l ≤ n / 2) {Mb Ml : ℝ}
    (hMb : Simple (angle n b) Mb) (hMl : Simple (angle n l) Ml) :
    sin (angle n (b + l)) * excess z R (b + l) ≤
      sin (angle n b) * (cos (angle n l) * excess z R b + Ml * V z R b) +
      sin (angle n l) * (cos (angle n b) * excess z R l + Mb * V z R l) := by
  have hp := pair_of_split hb hl hk
  have h₁ : Valid (angle n b) Mb := ⟨angle_pos hb, hp.right.2, hMb.bound⟩
  have h₂ : Valid (angle n l) Ml := ⟨angle_pos hl, hp.left.2, hMl.bound⟩
  rcases le_total (Y z R (b+l) - Y z R 1) 0 with h | h
  · rw [excess, max_eq_right h, mul_zero]
    exact add_nonneg
      (mul_nonneg h₁.sin_pos.le (add_nonneg
        (mul_nonneg h₂.cos_pos.le (excess_nonneg z R b))
        (mul_nonneg h₂.K_pos.le (V_nonneg hz hR hb (by omega)))))
      (mul_nonneg h₂.sin_pos.le (add_nonneg
        (mul_nonneg h₁.cos_pos.le (excess_nonneg z R l))
        (mul_nonneg h₁.K_pos.le (V_nonneg hz hR hl (by omega)))))
  · have he (j : ℕ) : Y z R j - Y z R 1 ≤ excess z R j := le_max_left _ _
    have h₃ := mul_le_mul_of_nonneg_left (he b) (mul_pos h₁.sin_pos h₂.cos_pos).le
    have h₄ := mul_le_mul_of_nonneg_left (he l) (mul_pos h₂.sin_pos h₁.cos_pos).le
    have h₅ := cone_split ho hz hR hb hl hk hMb hMl
    rw [excess, max_eq_left h, angle_add, sin_add]
    rw [angle_add, sin_add] at h₅
    linarith

def contribution (z : Fin n → ℂ) (R : ℝ) (β p : ℕ → ℝ) (j k : ℕ) : ℝ :=
  sin (angle n j) ^ 2 *
    (β k * sin (angle n (k-j)) * cos (angle n (k-j)) * excess z R j +
      β k * sin (angle n (k-j)) ^ 2 * p (k-j) * V z R j)

theorem Prefix.at_parent (hw : Prefix n r ω β p) (ho : BoundaryOrder z)
    (hz : Function.Injective z) (hR : 0 < R) (hr : r ≤ n / 2) (hk : k ∈ Icc 1 r) :
    β k * sin (angle n k) * splitZ n k / 2 * excess z R k ≤
      ∑ j ∈ Ico 1 k, contribution z R β p j k := by
  obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
  have hstep (j : ℕ) (hj : j ∈ Ico 1 k) :
      β k * sin (angle n k) * (sin (angle n j) * sin (angle n (k-j))) * excess z R k ≤
      contribution z R β p j k + contribution z R β p (k-j) k := by
    obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
    have hs := hw.simple j (mem_Ico.mpr ⟨hj₁, by omega⟩)
    have ht := hw.simple (k-j) (mem_Ico.mpr ⟨by omega, by omega⟩)
    have he := split_excess ho hz hR (b := j) (l := k-j) hj₁ (by omega) (by omega) hs ht
    rw [Nat.add_sub_of_le hj₂.le] at he
    have hm := mul_le_mul_of_nonneg_left he
      (mul_nonneg (hw.nonneg k (mem_Icc.mpr ⟨by omega, hk₂⟩))
        (mul_nonneg (sin_angle_pos hj₁ (by omega : j ≤ n / 2)).le
          (sin_angle_pos (by omega : 0 < k - j) (by omega : k - j ≤ n / 2)).le))
    unfold contribution
    rw [Nat.sub_sub_self hj₂.le]
    linarith
  have hs := sum_le_sum hstep
  rw [sum_add_distrib, sum_reflect_split (fun j => contribution z R β p j k) k,
    ← Finset.sum_mul, ← Finset.mul_sum] at hs
  unfold splitZ
  linarith

theorem sum_contribution (z : Fin n → ℂ) (R : ℝ) (β p : ℕ → ℝ) (j r : ℕ) :
    (∑ k ∈ Ioc j r, contribution z R β p j k) =
      sin (angle n j) ^ 2 * prefixU n r β j * excess z R j +
      prefixCost n r β p j * V z R j := by
  unfold contribution prefixU prefixCost
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  ring

theorem prefix_transfer (ho : BoundaryOrder z) (hz : Function.Injective z) (hR : 0 < R)
    (hr : r ≤ n / 2) (hw : Prefix n r ω β p) :
    (∑ j ∈ Icc 1 r, ω j * Y z R j) ≤
      (∑ j ∈ Icc 1 r, ω j) * Y z R 1 +
      ∑ j ∈ Icc 1 r, prefixCost n r β p j * V z R j := by
  have h₁ := sum_le_sum (s := Icc 1 r) (fun k hk => hw.at_parent ho hz hR hr hk)
  rw [sum_prefix_swap (contribution z R β p) r] at h₁
  simp_rw [sum_contribution] at h₁
  rw [sum_add_distrib] at h₁
  have h₂ : (∑ j ∈ Icc 1 r, ω j * Y z R j) -
      (∑ j ∈ Icc 1 r, ω j) * Y z R 1 +
      (∑ j ∈ Icc 1 r, sin (angle n j) ^ 2 * prefixU n r β j * excess z R j) ≤
      ∑ k ∈ Icc 1 r, β k * sin (angle n k) * splitZ n k / 2 * excess z R k := by
    rw [Finset.sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun k hk => ?_
    by_cases hk' : k = 1
    · simp [hk', excess]
    have ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
    have ha := mul_le_mul_of_nonneg_right (hw.capacity k (mem_Icc.mpr ⟨by omega, hk₂⟩))
      (excess_nonneg z R k)
    have hb := mul_le_mul_of_nonneg_left
      (show Y z R k - Y z R 1 ≤ excess z R k from le_max_left _ _) (hw.weight_nonneg k hk)
    linarith
  linarith

omit [NeZero n] in
theorem prefixCost_zero (n r : ℕ) (β p : ℕ → ℝ) {j : ℕ} (hj : r ≤ j) :
    prefixCost n r β p j = 0 := by
  simp [prefixCost, Ioc_eq_empty_of_le hj]

omit [NeZero n] in
theorem sum_prefix_layers (hr : r ≤ n / 2) (f : ℕ → ℝ) (hf : ∀ j ∈ layers n, r < j → f j = 0) :
    (∑ j ∈ layers n, f j) = ∑ j ∈ Icc 1 r, f j := by
  symm
  refine sum_subset (fun j hj => mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hr⟩)
    (fun j hj hj' => hf j hj ?_)
  exact lt_of_not_ge (fun h => hj' (mem_Icc.mpr ⟨(mem_layers.mp hj).1, h⟩))

theorem prefix_transfer_layers (ho : BoundaryOrder z) (hz : Function.Injective z) (hR : 0 < R)
    (hr : r ≤ n / 2) (hw : Prefix n r ω β p) (hω : ∀ j ∈ layers n, r < j → ω j = 0) :
    (∑ j ∈ layers n, ω j * Y z R j) ≤
      (∑ j ∈ layers n, ω j) * Y z R 1 +
      ∑ j ∈ layers n, prefixCost n r β p j * V z R j := by
  rw [sum_prefix_layers hr (fun j => ω j * Y z R j)
    (fun j hj h => by rw [hω j hj h, zero_mul]), sum_prefix_layers hr ω hω,
    sum_prefix_layers hr (fun j => prefixCost n r β p j * V z R j)
      (fun _ _ h => by rw [prefixCost_zero n r β p h.le, zero_mul])]
  exact prefix_transfer ho hz hR hr hw

end Erdos1045.Perimeter
