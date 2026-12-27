module

public import Diameter.PerimeterKernel

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter

open Real Finset

variable {n r j k : ℕ} {ω β p u : ℕ → ℝ}

/-- The comparison operator for the sine convolution. -/
def difference (n : ℕ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  u (k-1) - 2 * cos (2 * angle n 1) * u k + u (k+1)

def kernel (n j k : ℕ) : ℝ := sin (2 * angle n (k-j))

private theorem kernel_step (n : ℕ) (hjk : j < k) :
    kernel n j (k+1) + kernel n j (k-1) = 2 * cos (2 * angle n 1) * kernel n j k := by
  have h₁ : angle n (k + 1 - j) = angle n (k-j) + angle n 1 := by
    rw [show k + 1 - j = k - j + 1 by omega, angle_add]
  have h₂ : angle n (k - 1 - j) = angle n (k-j) - angle n 1 := by
    rw [show k - 1 - j = k - j - 1 by omega, angle_sub n (by omega)]
  unfold kernel
  rw [h₁, h₂, mul_add, mul_sub, sin_add, sin_sub]
  ring

/-- Discrete summation by parts with a sine test function.
    It keeps the terminal boundary contribution rather than discarding it first. -/
theorem sine_convolution (n : ℕ) (u : ℕ → ℝ) (hjr : j ≤ r) :
    (∑ k ∈ Ioc j r, kernel n j k * difference n u k) =
      sin (2 * angle n 1) * u j +
      kernel n j r * u (r+1) - kernel n j (r+1) * u r := by
  let f (k : ℕ) := kernel n j (k-1) * u k - kernel n j k * u (k-1)
  have he (k : ℕ) (hk : k ∈ Ioc j r) :
      kernel n j k * difference n u k = f (k+1) - f k := by
    have h := kernel_step n (mem_Ioc.mp hk).1
    unfold f difference
    rw [Nat.add_sub_cancel]
    linear_combination u k * h
  have hi : Ioc j r = Ico (j+1) (r+1) := by ext; simp only [mem_Ico, mem_Ioc]; omega
  have h₁ : kernel n j j = 0 := by simp [kernel, angle]
  have h₂ : kernel n j (j+1) = sin (2 * angle n 1) := by simp [kernel]
  rw [sum_congr rfl he, hi, sum_Ico_sub f (by omega)]
  unfold f
  simp only [Nat.add_sub_cancel, h₁, h₂]
  ring

theorem kernel_source (n j k : ℕ) (β : ℕ → ℝ) :
    kernel n j k * (sin (angle n 1) * cos (angle n 1) * β k) =
      sin (2 * angle n 1) * (β k * sin (angle n (k-j)) * cos (angle n (k-j))) := by
  unfold kernel
  rw [sin_two_mul, sin_two_mul]
  ring

variable [NeZero n]

theorem double_angle_le {k : ℕ} (hk : k ≤ n / 4) : 2 * angle n k ≤ π / 2 := by
  rw [two_mul, ← angle_add]
  exact angle_le (by omega)

theorem kernel_mono (_hjk : j ≤ k) (h : k ≤ r) (hr : r - j ≤ n / 4) :
    kernel n j k ≤ kernel n j r := by
  unfold kernel
  have h₀ : 0 ≤ angle n (k-j) := by unfold angle; positivity
  apply sin_mono (by linarith) (double_angle_le hr)
  rw [angle_mul n (k-j), angle_mul n (r-j)]
  have h₁ : ((k-j : ℕ) : ℝ) ≤ (r-j : ℕ) := by exact_mod_cast Nat.sub_le_sub_right h j
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁
    (angle_pos (n := n) (by decide : 0 < 1)).le) (by norm_num)

theorem kernel_nonneg (hjk : j ≤ k) (hr : k - j ≤ n / 4) : 0 ≤ kernel n j k := by
  have h₀ : kernel n j j = 0 := by simp [kernel, angle]
  exact h₀.symm.trans_le (kernel_mono le_rfl hjk hr)

/-- A supersolution of the local three-term recurrence controls every earlier layer. -/
theorem prefixU_le (hr : r ≤ n / 4) (hj : j ∈ Icc 1 r)
    (hend : 0 ≤ u (r+1)) (hdecr : u (r+1) ≤ u r)
    (hforce : ∀ k ∈ Icc 2 r, sin (angle n 1) * cos (angle n 1) * β k ≤ difference n u k) :
    prefixU n r β j ≤ u j := by
  obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
  have hsin : 0 < sin (2 * angle n 1) :=
    sin_pos_of_pos_of_lt_pi (mul_pos (by norm_num) (angle_pos (by decide)))
      ((double_angle_le (hj₁.trans (hj₂.trans hr))).trans_lt (by linarith [pi_pos]))
  have h₁ := kernel_mono hj₂ (Nat.le_succ r) (show r + 1 - j ≤ n / 4 by omega)
  have h₂ := kernel_nonneg hj₂ (show r - j ≤ n / 4 by omega)
  have ht := mul_le_mul h₁ hdecr hend (h₂.trans h₁)
  apply le_of_mul_le_mul_left _ hsin
  unfold prefixU
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ k ∈ Ioc j r, kernel n j k * difference n u k) ?_ ?_
  · refine sum_le_sum fun k hk => ?_
    obtain ⟨hk₁, hk₂⟩ := mem_Ioc.mp hk
    rw [← kernel_source]
    exact mul_le_mul_of_nonneg_left (hforce k (mem_Icc.mpr ⟨by omega, hk₂⟩))
      (kernel_nonneg hk₁.le (by omega))
  · rw [sine_convolution n u hj₂]
    linarith

theorem Prefix.of_super (hr : r ≤ n / 4)
    (hw : ∀ j ∈ Icc 1 r, 0 ≤ ω j) (hβ : ∀ k ∈ Icc 2 r, 0 ≤ β k)
    (hp : ∀ l ∈ Ico 1 r, Simple (angle n l) (sin (angle n l) * p l))
    (hend : 0 ≤ u (r+1)) (hdecr : u (r+1) ≤ u r)
    (hforce : ∀ k ∈ Icc 2 r, sin (angle n 1) * cos (angle n 1) * β k ≤ difference n u k)
    (hcap : ∀ k ∈ Icc 2 r, ω k + sin (angle n k) ^ 2 * u k ≤
      β k * sin (angle n k) * splitZ n k / 2) :
    Prefix n r ω β p := by
  refine ⟨hw, hβ, hp, fun k hk => ?_⟩
  have hk' : k ∈ Icc 1 r := mem_Icc.mpr
    ⟨le_trans (by decide : 1 ≤ 2) (mem_Icc.mp hk).1, (mem_Icc.mp hk).2⟩
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (prefixU_le hr hk' hend hdecr hforce) (sq_nonneg _))).trans (hcap k hk)

end Erdos1045.Perimeter
