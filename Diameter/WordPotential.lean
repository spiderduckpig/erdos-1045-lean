module

public import Diameter.WordRadial
public import Diameter.TailMean
import Diameter.BuildAfterFrozenArcBound

/-!
# A support inequality for the normal coordinate and the radial cost
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Word

open Finset Real Spectral
open Tail (mean grid realList)

variable {n m : ℕ} [NeZero n] [NeZero m] {B C : ℝ} {z : Fin (2 * m) → ℂ}

theorem potential_sup (he : Even n) (hC : 0 ≤ C)
    (hc : 2 * (∑ k : ZMod n, Box.gamma n k.val) ≤ π ^ 2 * C)
    (f : Fin n → ℝ) (i : Fin n) : |Box.T f i| ≤ √(Box.V f) * (π * √C) := by
  have hi := inversion (realList (grid (Box.T f))) (ZMod.finEquiv n i)
  rw [realList, Tail.grid_apply] at hi
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hi]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_w, mul_one, Tail.norm_hat_T he]
  have h₁ (k : ZMod n) (_ : k ∈ univ) := Box.gamma_nonneg n k.val
  have h₂ (k : ZMod n) (hk : k ∈ univ) :=
    mul_nonneg (h₁ k hk) (sq_nonneg ‖hat (realList (grid f)) k‖)
  have h₃ (k : ZMod n) (_ : k ∈ univ) :
      (Box.gamma n k.val * ‖hat (realList (grid f)) k‖) ^ 2 ≤
      Box.gamma n k.val * (Box.gamma n k.val * ‖hat (realList (grid f)) k‖ ^ 2) := by
    exact le_of_eq (by ring)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (Box.V_nonneg f), Real.sq_sqrt hC]
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ h₁ h₂ h₃).trans ?_
  rw [← Tail.V_fourier]
  linarith only [mul_le_mul_of_nonneg_left hc (Box.V_nonneg f)]

theorem potential_abs_mean (f : Fin n → ℝ) :
    mean (fun i => |Box.T f i|) = 2 * ∑ i, |Box.potential (Box.matrix n) f i| := by
  simp only [mean, Box.T, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
    abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← mul_sum]
  have hn := NeZero.ne (n : ℝ)
  field_simp

theorem support_estimate (hb : ∀ s : Fin (2 * m) → Bool, Anti s → Box.score s ≤ B)
    (f e : Fin (2 * m) → ℝ) (hf : ∀ i, |f i| ≤ Box.amplitude (2 * m) + e i) :
    Box.V f ≤ B + mean (fun i => |Box.T f i| * e i) := by
  have h := Tail.mean_le (f := fun i => f i * Box.T f i)
    (g := fun i => Box.amplitude (2 * m) * |Box.T f i| + |Box.T f i| * e i)
    (fun i => calc
      _ ≤ |f i * Box.T f i| := le_abs_self _
      _ = |f i| * |Box.T f i| := abs_mul _ _
      _ ≤ (Box.amplitude (2 * m) + e i) * |Box.T f i| :=
        mul_le_mul_of_nonneg_right (hf i) (abs_nonneg _)
      _ = _ := by ring)
  rw [Tail.mean_self_T, Tail.mean_add, Tail.mean_mul, potential_abs_mean] at h
  linarith only [h, Box.V_potential_bound hb f]

theorem normalCoord_support (hf : Feasible z)
    (hb : ∀ s : Fin (2 * m) → Bool, Anti s → Box.score s ≤ B) :
    Box.V (normalCoord z) ≤ B +
      (∑ i, |grid (Box.T (normalCoord z)) i| * Tail.forward (grid (tangentCoord z)) i) / 2 +
      mean (fun i => |Box.T (normalCoord z) i| * radialError z i) := by
  let f := normalCoord z
  let t := tangentCoord z
  let a := radialError z
  have hs := support_estimate hb f (fun i => (m : ℝ) * (t (i + 1) - t i) + a i)
    (fun i => by rw [← add_assoc]; exact normalCoord_bound hf i)
  have he : (∑ i, |grid (Box.T f) i| * Tail.forward (grid t) i) =
      ∑ i, |Box.T f i| * (t (i + 1) - t i) := by
    symm
    refine Fintype.sum_equiv (ZMod.finEquiv (2 * m)).toEquiv _ _ fun i => ?_
    change _ = |grid (Box.T f) (ZMod.finEquiv (2 * m) i)| *
      Tail.forward (grid t) (ZMod.finEquiv (2 * m) i)
    rw [Tail.forward, ← map_one (ZMod.finEquiv (2 * m)), ← map_add, Tail.grid_apply,
      Tail.grid_apply, Tail.grid_apply]
  refine hs.trans_eq ?_
  change B + mean (fun i => |Box.T f i| * ((m : ℝ) * (t (i + 1) - t i) + a i)) =
    B + (∑ i, |grid (Box.T f) i| * Tail.forward (grid t) i) / 2 +
      mean (fun i => |Box.T f i| * a i)
  rw [he]
  simp only [mean, mul_add, sum_add_distrib,
    mul_left_comm _ (m : ℝ), ← mul_sum]
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [← add_assoc B]
  congr 2
  push_cast
  field_simp

theorem radial_estimate (hm : 2 ≤ m) (hf : Feasible z) (hC : 0 ≤ C)
    (hc : 2 * (∑ k : ZMod (2 * m), Box.gamma (2 * m) k.val) ≤ π ^ 2 * C)
    (f : Fin (2 * m) → ℝ) :
    mean (fun i => |Box.T f i| * radialError z i) ≤
      √(Box.V f) * (√C * Cone.deficit z) := by
  have hr : mean (radialError z) ≤ Cone.deficit z / π := by
    rw [mean, ← div_eq_inv_mul]
    exact radialError_bound hm hf
  have h := Tail.mean_le (fun i => mul_le_mul_of_nonneg_right
    (potential_sup (even_two_mul m) hC hc f i) (radialError_nonneg hf i))
  rw [Tail.mean_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq ?_)
  field_simp

end Erdos1045.Word
