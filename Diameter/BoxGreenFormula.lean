module

public import Diameter.Defs
public import Diameter.BoxQuarterCos
public import Diameter.BoxResponseMoment
public import Diameter.EvenRecurrence

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green

open Real Finset

variable {m : ℕ}

theorem cos_difference (m : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    cos (b m * (↑(j + 1) : ℝ)) - 2 * cos (b m) * cos (b m * j) +
      cos (b m * (↑(j - 1) : ℝ)) = 0 := by
  rw [Nat.cast_add, Nat.cast_sub hj, Nat.cast_one, mul_add, mul_sub,
    mul_one, cos_add, cos_sub]
  ring

theorem kernel_representation (hm : 2 ≤ m) :
    ∃ c : ℝ, ∀ j : ℕ, j ≤ h m + 1 →
      kernel (2 * m) j = c * cos (b m * j) + response m j := by
  have hm₀ : 0 < m := by omega
  let c := kernel (2 * m) (h m) / cos (b m * h m)
  let Q := fun j : ℕ => kernel (2 * m) j = c * cos (b m * j) + response m j
  have hc : 0 < cos (b m * h m) := by
    have ht := green_site_lt hm₀ (le_refl (h m))
    have hn : 0 ≤ b m * h m := by unfold b; positivity
    exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ht⟩
  have h₀ : Q (h m) := by
    dsimp only [Q, c]
    rw [response_zero (le_refl _), add_zero, div_mul_cancel₀ _ hc.ne']
  have h₁ : Q (h m + 1) := by
    dsimp only [Q]
    rw [response_zero (by omega), add_zero]
    by_cases he : Even m
    · have heq : h m + 1 = m / 2 := by
        rw [Nat.even_iff] at he
        unfold h
        omega
      rw [heq, quarter_kernel hm₀ he, quarter_cos hm₀ he, mul_zero]
    · rw [Nat.even_iff] at he
      have heq : h m + 1 = m - h m := by unfold h; omega
      have hle : h m ≤ m := by unfold h; omega
      rw [heq, reflect_kernel hm₀ hle, reflect_cos hm₀ hle, mul_neg]
      dsimp only [c]
      rw [div_mul_cancel₀ _ hc.ne']
  have hpair : ∀ j : ℕ, j ≤ h m → Q j ∧ Q (j + 1) := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact ⟨h₀, h₁⟩
    | of_succ k hk ih =>
      refine ⟨?_, ih.1⟩
      obtain ⟨ha, hb⟩ := ih
      dsimp only [Q] at ha hb ⊢
      have hu : k + 1 < m := by unfold h at hk; omega
      have hK := EvenTrial.kernel_recurrence (show 1 ≤ k + 1 by omega) hu
      have hr := response_difference hm (mem_Icc.mpr ⟨show 1 ≤ k + 1 by omega, hk⟩)
      have ht := cos_difference m (show 1 ≤ k + 1 by omega)
      simp only [Nat.add_sub_cancel] at hK hr ht
      rw [ha, hb] at hK
      linarith only [hK, hr, congrArg (c * ·) ht]
  refine ⟨c, fun j hj => ?_⟩
  rcases eq_or_lt_of_le hj with rfl|hle
  · exact h₁
  · exact (hpair j (by omega)).1

theorem representation_constant (hm : 2 ≤ m) {c : ℝ}
    (hc : ∀ j : ℕ, j ≤ h m + 1 →
      kernel (2 * m) j = c * cos (b m * j) + response m j) : c = D m := by
  have hm₀ : 0 < m := by omega
  have hr : (0 : ℝ) < m := by exact_mod_cast hm₀
  have hsum :
      (∑ j ∈ Icc 1 (h m), kernel (2 * m) j * cos (b m * j)) =
      c * (∑ j ∈ Icc 1 (h m), cos (b m * j) ^ 2) +
        (∑ j ∈ Icc 1 (h m), response m j * cos (b m * j)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [hc j ((mem_Icc.mp hj).2.trans (by omega))]
    ring
  have hzero := hc 0 (by omega)
  simp only [Nat.cast_zero, mul_zero, cos_zero, mul_one] at hzero
  have hK := quarter_kernel_mul hm₀
  rw [hzero, hsum] at hK
  have he : c * ((m : ℝ) / 4) +
      tan (a m) / 2 * ∑ s ∈ Icc 1 (h m), (s : ℝ) * cot (b m * s) = 0 := by
    rw [← quarter_cos_sq hm, ← response_moment hm₀]
    linarith only [hK]
  unfold D
  generalize (∑ s ∈ Icc 1 (h m), (s : ℝ) * cot (b m * s)) = v at he ⊢
  field_simp
  linarith only [he]

/-- Exact quarter-grid Green representation. The boundary fixes the sine
component and the vanishing first Fourier multiplier fixes the cosine. -/
theorem green_formula (hm : 2 ≤ m) : Formula m := by
  obtain ⟨c, hc⟩ := kernel_representation hm
  have he := representation_constant hm hc
  intro j hj
  rw [hc j hj, he, response_eq (by omega)]

end Erdos1045.Box.Green
