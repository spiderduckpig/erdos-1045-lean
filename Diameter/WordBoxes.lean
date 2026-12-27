module

public import Diameter.WordSupport
public import Diameter.ConeDualLegal

/-!
# Linear support constraints for dual certificates

A weighted Young inequality charges the two error terms separately.
The resulting inequality is summed over the box entries of a dual row.
-/

@[expose] public section

namespace Erdos1045.Cone.Dual

open Real Spectral

variable {V S B C₁ C₂ D D₀ N : ℝ}

private theorem young {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    x * y ≤ a * x ^ 2 + y ^ 2 / (4 * a) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (2 * a * x - y)]

theorem box_price (hV : 0 ≤ V) (hS : 0 ≤ S) (hp : 0 ≤ C₁) (hq : 0 ≤ C₂)
    (hd : 0 ≤ D) (hD : D ≤ D₀)
    (hs : V ≤ B + √V * (√C₁ * D + √C₂ * √S / N))
    {p η : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hη : 0 < η) :
    (1 - η) * V ≤ B + C₁ * D₀ * D / (4 * η * p) +
      C₂ * S / (4 * η * (1 - p) * N ^ 2) := by
  have h₁ := young (mul_pos hη hp₀) (√V) (√C₁ * D)
  have h₂ := young (mul_pos hη (sub_pos.mpr hp₁)) (√V) (√C₂ * √S / N)
  rw [Real.sq_sqrt hV, mul_pow, Real.sq_sqrt hp, ← mul_assoc 4] at h₁
  rw [Real.sq_sqrt hV, div_pow, mul_pow, Real.sq_sqrt hq, Real.sq_sqrt hS,
    ← mul_assoc 4] at h₂
  have h₃ : C₁ * D ^ 2 / (4 * η * p) ≤ C₁ * D₀ * D / (4 * η * p) := by
    exact div_le_div_of_nonneg_right
      (by rw [sq, ← mul_assoc]; gcongr) (by positivity)
  simp only [div_eq_mul_inv, mul_inv_rev] at hs h₁ h₂ h₃ ⊢
  linarith only [hs, h₁, h₂, h₃]

private theorem aggregate (L : List (ℝ × ℝ × ℝ))
    (hL : ∀ a ∈ L, 0 < a.1 ∧ a.1 < 1 ∧ 0 < a.2.1 ∧ a.2.1 < 1 ∧ 0 ≤ a.2.2)
    (h : ∀ p η : ℝ, 0 < p → p < 1 → 0 < η → (1 - η) * V ≤
      B + C₁ * D₀ * D / (4 * η * p) + C₂ * S / (4 * η * (1 - p) * N ^ 2)) :
    (L.map (fun a => a.2.2 * (1 - a.2.1))).sum * V -
      (L.map (fun a => a.2.2 * C₂ / (4 * a.2.1 * (1 - a.1) * N ^ 2))).sum * S -
      (L.map (fun a => a.2.2 * (2 * D₀ * C₁) / (4 * a.2.1 * a.1))).sum * (D / 2) ≤
      (L.map (fun a => a.2.2 * B)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨h₁,h₂,h₃,_,h₄⟩ := hL a (by simp)
    have ht := ih (fun b hb => hL b (List.mem_cons_of_mem _ hb))
    have ha := mul_le_mul_of_nonneg_left (h _ _ h₁ h₂ h₃) h₄
    simp only [List.map_cons, List.sum_cons]
    simp only [div_eq_mul_inv] at ht ha ⊢
    linarith only [ht, ha]

variable {m : ℕ} [NeZero m] {z : Fin (2 * m) → ℂ} {w : Dual}

theorem boxes_le (hw : w.Legal (2 * m)) (hD : deficit z ≤ D₀)
    (hm : 2 ≤ m) (hf : Feasible z)
    (hb : ∀ s : Fin (2 * m) → Bool, Word.Anti s → Box.score s ≤ B)
    (hp : 0 ≤ C₁) (hq : 0 ≤ C₂)
    (h₁ : 2 * (∑ k : ZMod (2 * m), Box.gamma (2 * m) k.val) ≤ π ^ 2 * C₁)
    (h₂ : ∀ k : ZMod (2 * m),
      4 * ((2 * m : ℕ) : ℝ) ^ 3 * sine (2 * m) k.val ^ 2 * Box.gamma (2 * m) k.val ≤
        C₂ * ((k.val : ℝ) * (((2 * m : ℕ) : ℝ) - (k.val : ℝ)))) :
    w.vCoef * Word.centerEnergy z - w.sCoef (2 * m) C₂ * Word.tangentEnergy z -
      (w.boxes.map (fun a => a.2.2 * (2 * D₀ * C₁) / (4 * a.2.1 * a.1))).sum *
        (deficit z / 2) ≤ (w.boxes.map (fun a => a.2.2 * B)).sum := by
  have hd : 0 ≤ deficit z := by
    rw [Word.deficit_sum]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => Word.radiusLoss_nonneg hf i)
  exact aggregate w.boxes hw.boxes (fun _ _ =>
    box_price (Word.centerEnergy_nonneg hm z) (Word.tangentEnergy_nonneg hm z)
      hp hq hd hD (Word.support_bound hm hf hb hp hq h₁ h₂))

end Erdos1045.Cone.Dual
