module

public import Diameter.Defs
public import Diameter.BoxResponse
import Diameter.BuildGroup0357

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green

open Real Finset

variable {m s : ℕ}

theorem ray_sum (hs : s ∈ Icc 1 (h m)) :
    ray m 0 s / 2 + (∑ j ∈ Icc 1 (h m), ray m j s * cos (b m * j)) =
      (s : ℝ) / 2 * sin (b m * s) := by
  obtain ⟨hl, hu⟩ := mem_Icc.mp hs
  let f := fun j : ℕ => ray m j s * cos (b m * j)
  let A := Icc (1 : ℕ) (s - 1)
  have hf : ∑ j ∈ A, f j = ∑ j ∈ Icc 1 (h m), ray m j s * cos (b m * j) := by
    apply sum_subset
    · intro j hj
      simp only [A, mem_Icc] at hj ⊢
      omega
    · intro j hj hno
      simp only [A, mem_Icc] at hj hno
      dsimp only [f]
      rw [ray_zero m (show s ≤ j by omega), zero_mul]
  have hr : ∑ j ∈ A, f j = ∑ j ∈ A, f (s - j) := by
    refine sum_bij' (fun j _ => s - j) (fun j _ => s - j) ?_ ?_ ?_ ?_ ?_
    all_goals
      intro j hj
      simp only [A, mem_Icc] at *
      first | omega | congr 1; omega
  have he : (∑ j ∈ A, f j) + (∑ j ∈ A, f (s - j)) =
      ((s : ℝ) - 1) * sin (b m * s) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _j ∈ A, sin (b m * s) := by
        refine sum_congr rfl fun j hj => ?_
        simp only [A, mem_Icc] at hj
        dsimp only [f, ray]
        rw [show s - (s - j) = j by omega, Nat.cast_sub (by omega : j ≤ s), mul_sub]
        have ht := sin_add (b m * s - b m * j) (b m * j)
        rw [sub_add_cancel] at ht
        linarith only [ht]
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, show A.card = s - 1 by
          rw [show A = Icc 1 (s - 1) by rfl, Nat.card_Icc]; omega,
          Nat.cast_sub hl, Nat.cast_one]
  rw [← hr] at he
  rw [← hf, ray, Nat.sub_zero]
  linarith only [he]

theorem response_moment (hm : 0 < m) :
    response m 0 / 2 + (∑ j ∈ Icc 1 (h m), response m j * cos (b m * j)) =
      tan (a m) / 2 * ∑ s ∈ Icc 1 (h m), (s : ℝ) * cot (b m * s) := by
  let d := fun s : ℕ => cos (b m * s) / sin (b m * s) ^ 2
  have he : ∀ j, response m j = ∑ s ∈ Icc 1 (h m), tan (a m) * d s * ray m j s := by
    intro j
    simp only [response, mul_sum, mul_assoc, d]
  simp only [he, sum_mul, sum_div]
  rw [sum_comm (f := fun j s => tan (a m) * d s * ray m j s * cos (b m * j)),
    ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hh := ray_sum hs
  have hsin := response_sin_pos hm hs
  calc
    _ = tan (a m) * d s *
        (ray m 0 s / 2 + ∑ j ∈ Icc 1 (h m), ray m j s * cos (b m * j)) := by
      simp only [mul_add, mul_sum, mul_div_assoc, mul_assoc]
    _ = _ := by
      rw [hh, cot_eq_cos_div_sin]
      dsimp only [d]
      field_simp

end Erdos1045.Box.Green
