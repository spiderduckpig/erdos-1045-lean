module

public import Diameter.Defs
public import Diameter.BoxQuarter

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green

open Real Finset

/-- One point source for the second difference, vanishing after its site. -/
def ray (m j s : ℕ) : ℝ := sin (b m * ((s - j : ℕ) : ℝ))

def response (m j : ℕ) : ℝ :=
  tan (a m) * ∑ s ∈ Icc 1 (h m), cos (b m * s) / sin (b m * s) ^ 2 * ray m j s

variable {m j s : ℕ}

theorem ray_zero (m : ℕ) (hs : s ≤ j) : ray m j s = 0 := by
  simp [ray, Nat.sub_eq_zero_of_le hs]

theorem response_zero (hj : h m ≤ j) : response m j = 0 := by
  unfold response
  rw [sum_eq_zero, mul_zero]
  intro s hs
  rw [ray_zero m ((mem_Icc.mp hs).2.trans hj), mul_zero]

theorem green_site_pos (hm : 0 < m) (hj : 0 < j) : 0 < b m * j := by
  unfold b
  positivity

theorem green_site_lt (hm : 0 < m) (hj : j ≤ h m) : b m * j < π / 2 := by
  have h₁ : 2 * (j : ℝ) < m := by
    exact_mod_cast (show 2 * j < m by unfold h at hj; omega)
  have h₂ : 0 < b m := div_pos pi_pos (by positivity)
  linarith only [mul_lt_mul_of_pos_left h₁ h₂, b_mul_m hm]

theorem response_sin_pos (hm : 0 < m) (hj : j ∈ Icc 1 (h m)) : 0 < sin (b m * j) :=
  sin_pos_of_pos_of_lt_pi (green_site_pos hm (mem_Icc.mp hj).1)
    (by linarith [green_site_lt hm (mem_Icc.mp hj).2, pi_pos])

theorem green_a_range (hm : 2 ≤ m) : 0 < a m ∧ a m < π / 2 := by
  have hn : (2 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 2 < 2 * m by omega)
  exact ⟨div_pos pi_pos (by linarith),
    div_lt_div_of_pos_left pi_pos (by norm_num) hn⟩

theorem green_scale_pos (hm : 2 ≤ m) : 0 < scale m :=
  div_pos (tan_pos_of_pos_of_lt_pi_div_two (green_a_range hm).1 (green_a_range hm).2)
    (green_a_range hm).1

theorem response_eq (hm : 0 < m) (j : ℕ) :
    response m j = tan (a m) * ∑ s ∈ Icc (max 1 j) (h m), F (b m * j) (b m * s) := by
  unfold response
  congr 1
  symm
  calc
    _ = ∑ s ∈ Icc (max 1 j) (h m), cos (b m * s) / sin (b m * s) ^ 2 * ray m j s := by
      refine sum_congr rfl fun s hs => ?_
      obtain ⟨hl, hu⟩ := mem_Icc.mp hs
      have h₁ : j ≤ s := by omega
      have h₂ := response_sin_pos hm (mem_Icc.mpr ⟨show 1 ≤ s by omega, hu⟩)
      rw [F, ray, Nat.cast_sub h₁, mul_sub, sin_sub, cot_eq_cos_div_sin]
      field_simp
    _ = _ := by
      apply sum_subset
      · exact fun s hs => mem_Icc.mpr ⟨(le_max_left _ _).trans (mem_Icc.mp hs).1,
          (mem_Icc.mp hs).2⟩
      · intro s hs hno
        simp only [mem_Icc] at hs hno
        rw [ray_zero m (show s ≤ j by omega), mul_zero]

theorem ray_difference (m s : ℕ) (hj : 1 ≤ j) :
    ray m (j + 1) s - 2 * cos (b m) * ray m j s + ray m (j - 1) s =
      if s = j then sin (b m) else 0 := by
  rcases lt_trichotomy s j with hl|rfl|hu
  · rw [ite_eq_right hl.ne, ray_zero m (by omega), ray_zero m (by omega),
      ray_zero m (by omega)]
    ring
  · simp [ray, show s - (s - 1) = 1 by omega]
  · rw [ite_eq_right hu.ne']
    let x := b m * ((s - j : ℕ) : ℝ)
    have he : ray m (j + 1) s = sin (x - b m) := by
      rw [ray, show s - (j + 1) = (s - j) - 1 by omega, Nat.cast_sub (by omega),
        Nat.cast_one, mul_sub, mul_one]
    have hf : ray m (j - 1) s = sin (x + b m) := by
      rw [ray, show s - (j - 1) = (s - j) + 1 by omega, Nat.cast_add, Nat.cast_one,
        mul_add, mul_one]
    rw [he, hf, show ray m j s = sin x from rfl, sin_sub, sin_add]
    ring

theorem response_difference (hm : 2 ≤ m) (hj : j ∈ Icc 1 (h m)) :
    response m (j + 1) - 2 * cos (b m) * response m j + response m (j - 1) =
      2 * sin (a m) ^ 2 * cos (b m * j) / sin (b m * j) ^ 2 := by
  have he : tan (a m) * sin (b m) = 2 * sin (a m) ^ 2 := by
    have hc := cos_pos_of_mem_Ioo ⟨by linarith [(green_a_range hm).1, pi_pos],
      (green_a_range hm).2⟩
    rw [b_eq, sin_two_mul, tan_eq_sin_div_cos]
    field_simp
  calc
    _ = ∑ s ∈ Icc 1 (h m), (tan (a m) * (cos (b m * s) / sin (b m * s) ^ 2)) *
        (ray m (j + 1) s - 2 * cos (b m) * ray m j s + ray m (j - 1) s) := by
      simp only [response, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      ring
    _ = _ := by
      simp only [ray_difference m _ (mem_Icc.mp hj).1, mul_ite, mul_zero, sum_ite_eq',
        ite_eq_left hj]
      rw [← he]
      ring

end Erdos1045.Box.Green
