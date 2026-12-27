module

public import Diameter.ConeAngle
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Real
open scoped Fin.NatCast

variable {n : ℕ} [NeZero n] {i : Fin n} {k : ℕ} {z w : Fin n → ℂ}

/-- Consecutive directed edges on a cyclic polygon. -/
def arc (i : Fin n) (k : ℕ) : Finset (Fin n) :=
  (range k).image (fun j : ℕ => i + (j : Fin n))

private theorem arc_inj (i : Fin n) (hk : k ≤ n) :
    Set.InjOn (fun j : ℕ => i + (j : Fin n)) (↑(range k) : Set ℕ) := by
  intro j hj l hl h
  have hj' := (mem_range.mp hj).trans_le hk
  have hl' := (mem_range.mp hl).trans_le hk
  have he := congrArg Fin.val (add_left_cancel h : (j : Fin n) = l)
  rwa [Fin.val_cast_of_lt hj', Fin.val_cast_of_lt hl'] at he

theorem arc_card (i : Fin n) (hk : k ≤ n) : (arc i k).card = k :=
  (card_image_of_injOn (arc_inj i hk)).trans (card_range k)

/-- The directed k-step chord, with no rescaling. -/
def displacement (z : Fin n → ℂ) (k : ℕ) (i : Fin n) : ℂ :=
  z (i + (k : Fin n)) - z i

theorem telescope (z : Fin n → ℂ) (i : Fin n) (hk : k ≤ n) :
    ∑ j ∈ arc i k, displacement z 1 j = displacement z k i := by
  unfold arc
  rw [sum_image (arc_inj i hk)]
  simpa only [displacement, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, add_assoc] using
    sum_range_sub (fun j : ℕ => z (i + (j : Fin n))) k

theorem closure (z : Fin n → ℂ) : ∑ j, displacement z 1 j = 0 := by
  unfold displacement
  rw [sum_sub_distrib, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight ((1 : ℕ) : Fin n)) _ _ fun _ => rfl

def chord (z w : Fin n → ℂ) (k : ℕ) (i : Fin n) :=
  displacement z k i / displacement w k i

theorem chord_mul (z : Fin n → ℂ) {j : Fin n} (hw : displacement w 1 j ≠ 0) :
    displacement w 1 j * chord z w 1 j = displacement z 1 j :=
  mul_div_cancel₀ _ hw

theorem arc_identity (z : Fin n → ℂ) (i : Fin n) (hk : k ≤ n)
    (hw : ∀ j, displacement w 1 j ≠ 0) :
    ∑ j ∈ arc i k, displacement w 1 j * chord z w 1 j = displacement z k i := by
  simp only [fun j => chord_mul z (hw j), telescope z i hk]

/-- The entropy estimate for one chord via the edge lengths on its own arc. -/
theorem length_bound (z : Fin n → ℂ) (i : Fin n) (hk : k ≤ n)
    {s U : ℝ} (hs : 0 < s) (hw : ∀ j, ‖displacement w 1 j‖ = s)
    (hc : ∀ j, 0 < ‖chord z w 1 j‖) (hu : ∑ j, phi ‖chord z w 1 j‖ ≤ U) :
    ‖displacement z k i‖ ≤ s * (k + √(2 * U * k) + U) := by
  have hw' : ∀ j, displacement w 1 j ≠ 0 :=
    fun j => norm_pos_iff.mp ((hw j).symm ▸ hs)
  have h := arc_length hc hu (arc i k)
  rw [arc_card i hk] at h
  rw [← arc_identity z i hk hw']
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, hw, ← mul_sum]
  exact mul_le_mul_of_nonneg_left h hs.le

/-- The real reference length factor and the centering correction are
parameters so that the same identity applies to both angular tests. -/
def direction (w : Fin n → ℂ) (k : ℕ) (i : Fin n) (u L : ℝ) (q : ℂ)
    (j : Fin n) : ℂ :=
  q * (((if j ∈ arc i k then (1 : ℂ) else 0) - k / (n : ℂ)) *
    (u * displacement w 1 j / displacement w k i) - L / (n : ℂ))

private theorem direction_core (z w : Fin n → ℂ) (i : Fin n) (hk : k ≤ n)
    (u L : ℝ) (q : ℂ) (c : Fin n → ℂ) (h : ∀ j, displacement w 1 j * c j = displacement z 1 j) :
    ∑ j, direction w k i u L q j * c j =
      q * (u * chord z w k i - L / (n : ℂ) * ∑ j, c j) := by
  let f (j : Fin n) := (u : ℂ) / displacement w k i * displacement z 1 j
  have he (j : Fin n) : direction w k i u L q j * c j =
      q * ((if j ∈ arc i k then f j else 0) - (k / (n : ℂ)) * f j -
        (L / (n : ℂ)) * c j) := by
    unfold direction f
    rw [← h]
    split <;> ring
  have hf : ∑ j, f j = 0 := by simp only [f, ← mul_sum, closure, mul_zero]
  have ha : ∑ j ∈ arc i k, f j = u * chord z w k i := by
    unfold f chord
    rw [← mul_sum, telescope z i hk]
    ring
  simp only [he, ← mul_sum, sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    hf, ha, mul_zero, sub_zero]

theorem direction_chord (z : Fin n → ℂ) (i : Fin n) (hk : k ≤ n)
    (u L : ℝ) (q : ℂ) (hw : ∀ j, displacement w 1 j ≠ 0) :
    ∑ j, direction w k i u L q j * chord z w 1 j =
      q * (u * chord z w k i - L / (n : ℂ) * ∑ j, chord z w 1 j) :=
  direction_core z w i hk u L q _ fun j => chord_mul z (hw j)

theorem direction_sum (w : Fin n → ℂ) (i : Fin n) (hk : k ≤ n)
    (u L : ℝ) (q : ℂ) (hw : displacement w k i ≠ 0) :
    ∑ j, direction w k i u L q j = q * ((u : ℂ) - L) := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h := direction_core w w i hk u L q (fun _ => 1) (fun j => mul_one _)
  simpa only [chord, div_self hw, mul_one, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_mul_cancel₀ _ hn] using h

end Erdos1045.Cone
