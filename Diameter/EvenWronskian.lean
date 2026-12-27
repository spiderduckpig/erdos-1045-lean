module

public import Diameter.Defs
public import Diameter.EvenRecurrence
public import Diameter.BoxTriple
import Diameter.BuildGroup0279

/-!
# The kernel Wronskian and its sign

The inhomogeneous recurrence telescopes after multiplication by the
fundamental cosine. Reflection at the quarter turn supplies the boundary term.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.EvenTrial

open Finset Real Box Box.Green

variable {m i j : ℕ}

theorem grid_angle_le (hij : i ≤ j) (m : ℕ) : b m * i ≤ b m * j := by
  have hb : 0 ≤ b m := by unfold b; positivity
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hij) hb

theorem before_quarter (hm : 0 < m) (hj : j ≤ h m) : b m * j < π / 2 := by
  have h₁ : (2 : ℝ) * j < m := by exact_mod_cast (show 2 * j < m by unfold h at hj; omega)
  rw [b, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_left h₁ pi_pos]

theorem quarter_cos_pos (hm : 0 < m) (hj : j ≤ h m) : 0 < cos (b m * j) := by
  have h₀ : 0 ≤ b m * j := by unfold b; positivity
  exact cos_pos_of_mem_Ioo ⟨by linarith only [pi_pos, h₀], before_quarter hm hj⟩

theorem quarter_cos_le (hm : 0 < m) (hij : i ≤ j) (hj : j ≤ h m) :
    cos (b m * j) ≤ cos (b m * i) := by
  have h₀ : 0 ≤ b m * i := by unfold b; positivity
  exact cos_le_cos_of_nonneg_of_le_pi h₀
    (by linarith only [pi_pos, before_quarter hm hj]) (grid_angle_le hij m)

/-- Discrete Wronskian of the fundamental cosine and the kernel. -/
def wronskian (m j : ℕ) : ℝ :=
  cos (b m * j) * kernel (2 * m) (↑(j + 1 : ℕ) : ℤ) -
    cos (b m * (j + 1 : ℕ)) * kernel (2 * m) j

private theorem cos_stencil (m j : ℕ) :
    cos (b m * (j + 1 + 1 : ℕ)) + cos (b m * j) =
      2 * cos (b m) * cos (b m * (j + 1 : ℕ)) := by
  push_cast
  rw [cos_add_cos, show (b m * (j + 1 + 1 : ℝ) + b m * j) / 2 = b m * (j + 1 : ℝ) by ring,
    show (b m * (j + 1 + 1 : ℝ) - b m * j) / 2 = b m by ring]
  ring

theorem wronskian_step (hu : j + 1 < m) :
    wronskian m (j + 1) - wronskian m j =
      2 * sin (a m) ^ 2 * cot (b m * (j + 1 : ℕ)) ^ 2 := by
  have e := kernel_recurrence (by omega : 1 ≤ j + 1) hu
  rw [Nat.add_sub_cancel] at e
  calc
    _ = cos (b m * (j + 1 : ℕ)) *
        (kernel (2 * m) (↑(j + 1 + 1 : ℕ) : ℤ) -
          2 * cos (b m) * kernel (2 * m) (↑(j + 1 : ℕ) : ℤ) + kernel (2 * m) j) := by
      unfold wronskian
      linear_combination -kernel (2 * m) (↑(j + 1 : ℕ) : ℤ) * cos_stencil m j
    _ = _ := by rw [e, cot_eq_cos_div_sin]; ring

private theorem quarter_reflect (hm : 0 < m) (he : i + j = m) :
    kernel (2 * m) j = -kernel (2 * m) i ∧ cos (b m * j) = -cos (b m * i) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have h₁ : (j : ℤ) = (m : ℤ) - i := by omega
  have h₂ : b m * j = π - b m * i := by
    have h : (i : ℝ) + j = m := by exact_mod_cast he
    rw [eq_sub_iff_add_eq, ← mul_add, add_comm (j : ℝ), h, b,
      div_mul_cancel₀ _ (by positivity)]
  exact ⟨by rw [h₁, kernel_reflect], by rw [h₂, cos_pi_sub]⟩

theorem wronskian_end (hm : 0 < m) : wronskian m (h m) = 0 := by
  unfold wronskian
  rcases (show h m + 1 + (h m + 1) = m ∨ h m + (h m + 1) = m by unfold h; omega)
    with he | he
  · obtain ⟨hk, hc⟩ := quarter_reflect hm he
    rw [show kernel (2 * m) (↑(h m + 1 : ℕ) : ℤ) = 0 by linarith only [hk],
      show cos (b m * (h m + 1 : ℕ)) = 0 by linarith only [hc]]
    ring
  · obtain ⟨hk, hc⟩ := quarter_reflect hm he
    rw [hk, hc]
    ring

theorem wronskian_eq (hm : 0 < m) (hj : j ≤ h m) :
    wronskian m j =
      -(2 * sin (a m) ^ 2) * ∑ s ∈ Ico j (h m), cot (b m * (s + 1 : ℕ)) ^ 2 := by
  have he : (∑ s ∈ Ico j (h m), (wronskian m (s + 1) - wronskian m s)) =
      ∑ s ∈ Ico j (h m), 2 * sin (a m) ^ 2 * cot (b m * (s + 1 : ℕ)) ^ 2 := by
    refine sum_congr rfl fun s hs => wronskian_step ?_
    have := (mem_Ico.mp hs).2
    unfold h at this
    omega
  rw [sum_Ico_sub _ hj, wronskian_end hm, zero_sub, ← mul_sum] at he
  rw [neg_mul, ← he, neg_neg]

theorem wronskian_nonpos (hm : 0 < m) (hj : j ≤ h m) : wronskian m j ≤ 0 := by
  rw [wronskian_eq hm hj, neg_mul]
  exact neg_nonpos.mpr (by positivity)

theorem kernel_ratio (hm : 0 < m) (hij : i ≤ j) (hj : j ≤ h m) :
    cos (b m * i) * kernel (2 * m) j ≤ cos (b m * j) * kernel (2 * m) i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have hj' : j ≤ h m := by omega
    have hw := sub_nonpos.mp (wronskian_nonpos hm hj')
    have hc := quarter_cos_pos hm hj'
    apply le_of_mul_le_mul_left _ hc
    have h₁ := mul_le_mul_of_nonneg_left hw (quarter_cos_pos hm (hij.trans hj')).le
    have h₂ := mul_le_mul_of_nonneg_left (ih hj') (quarter_cos_pos hm hj).le
    linarith only [h₁, h₂]

end Erdos1045.EvenTrial
