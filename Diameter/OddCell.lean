module

public import Diameter.Defs
public import Diameter.OddCellBound

/-!
# Third-harmonic concentration by exact cell integration

The high harmonic is projected onto its maximizing phase. Pairing it
with the first harmonic gives a nonnegative test against the deficit
at the third harmonic. No half-period assumption on the signs is needed.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green

open Real

namespace Cell

private theorem pair (x y : ℝ) : cos (x+y) + cos (x-y) = 2 * (cos x * cos y) := by
  rw [Real.cos_add, Real.cos_sub]
  ring

theorem high_pair {l : ℕ} (hl : l = 5 ∨ l = 7) (p q : ℝ) :
    ∃ r : ℝ, ∀ x : ℝ, cos ((l:ℝ)*x+q) + cos ((1:ℕ)*x+r) =
      2 * (cos (3*x+p) * cos (((l-3:ℕ):ℝ)*x+(q-p))) := by
  rcases hl with rfl | rfl
  · refine ⟨p-(q-p), fun x ↦ ?_⟩
    norm_num
    rw [← pair, show 3*x+p+(2*x+(q-p)) = 5*x+q by ring,
      show 3*x+p-(2*x+(q-p)) = x+(p-(q-p)) by ring]
  · refine ⟨(q-p)-p, fun x ↦ ?_⟩
    norm_num
    rw [← pair, show 3*x+p+(4*x+(q-p)) = 7*x+q by ring,
      show 3*x+p-(4*x+(q-p)) = -(x+(q-p-p)) by ring, Real.cos_neg]

theorem high_bound {n : ℕ} [NeZero n] {f : Fin n → ℝ} {A : ℝ}
    (hf : IsSign A f) (ha : 0 ≤ A) {l : ℕ} (hl : l = 5 ∨ l = 7) :
    2*π * (sinc n l * mode f l) ≤
      2 * (A * 4 - 2*π * (sinc n 3 * mode f 3)) + 2*π * (sinc n 1 * mode f 1) := by
  obtain ⟨p, hp⟩ := response_peak f (by decide : 0 < 3)
  obtain ⟨q, hq⟩ := response_peak f (show 0 < l by omega)
  obtain ⟨r, hr⟩ := high_pair hl p q
  have he : response f l q + response f 1 r =
      2 * weighted f (fun x => cos (3*x+p) * cos (((l-3:ℕ):ℝ)*x+(q-p))) := by
    unfold response
    rw [← weighted_add f (g := fun x => cos ((l:ℝ)*x+q))
      (h := fun x => cos (((1:ℕ):ℝ)*x+r)) (by fun_prop) (by fun_prop), ← weighted_mul]
    exact congrArg (weighted f) (funext hr)
  have h := third_cross_bound hf ha p (q-p) (show l-3 = 2 ∨ l-3 = 4 by omega)
  linarith only [h, response_one_lower f r, hp, hq, he]

end Cell

private theorem rho_area (m : ℕ) : 2*π * rho m = amplitude (2*m) * 4 := by
  rw [rho]
  field_simp
  ring

theorem cell_three {m : ℕ} (hm : 64 ≤ m) {f : Fin (2*m) → ℝ}
    (hf : IsSign (amplitude (2*m)) f) :
    sinc (2*m) 3 * mode f 3 ≤ rho m := by
  let : NeZero (2*m) := ⟨by omega⟩
  obtain ⟨p, hp⟩ := Cell.response_peak f (by decide : 0 < 3)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*π)
  rw [← hp, rho_area]
  exact Cell.third_bound hf (amplitude_pos (by omega)).le p

theorem cell_high {m : ℕ} (hm : 64 ≤ m) {f : Fin (2*m) → ℝ}
    (hf : IsSign (amplitude (2*m)) f) {l : ℕ} (hl : l = 5 ∨ l = 7) :
    sinc (2*m) l * mode f l ≤ 2 * (rho m - sinc (2*m) 3 * mode f 3) +
      sinc (2*m) 1 * mode f 1 := by
  let : NeZero (2*m) := ⟨by omega⟩
  have ht := Cell.high_bound hf (amplitude_pos (by omega)).le hl
  rw [← rho_area m] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*π)
  linarith only [ht]

end Erdos1045.Box.Green
