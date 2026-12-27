module

public import Diameter.WordAction
public import Mathlib.Order.WellFounded
import Diameter.BuildGroup0065

/-!
# Uniqueness of the oriented cyclic indexing

On a strictly counterclockwise list, any permutation preserving the
orientation is a cyclic shift. An orientation-reversing motion can be
handled by first reversing the indices.
-/

@[expose] public section

namespace Erdos1045.Word

open scoped ComplexConjugate

variable {n : ℕ} {z w : Fin n → ℂ}

theorem order_direct (ho : BoundaryOrder z) {u p : ℂ} (hu : ‖u‖ = 1)
    (hw : ∀ i, w i = p + u * z i) : BoundaryOrder w := by
  intro i j k hij hjk
  have he : orient (w i) (w j) (w k) = orient (z i) (z j) (z k) := by
    simpa only [hw, orient, add_sub_add_left_eq_sub, sub_zero] using
      orient_direct hu 0 (z i) (z j) (z k)
  rw [he]
  exact ho hij hjk

variable [NeZero n]

theorem order_fixed (ho : BoundaryOrder z) (p : Equiv.Perm (Fin n))
    (hp : BoundaryOrder (z ∘ p)) (h₀ : p 0 = 0) : ∀ i, p i = i := by
  have hval : (0 : Fin n).val = 0 := rfl
  have hp' (i : Fin n) (hi : i ≠ 0) : 0 < p i := by
    have hn := p.injective.ne hi
    rw [h₀] at hn
    omega
  have hmono : StrictMono p := by
    intro i j hij
    have hj : 0 < p j := hp' j (by omega)
    by_cases hi : i = 0
    · rw [hi, h₀]
      exact hj
    by_contra! hle
    have hji : p j < p i := lt_of_le_of_ne hle (p.injective.ne hij.ne')
    have h₁ := ho hj hji
    have h₂ := hp (by omega : 0 < i) hij
    simp only [Function.comp_apply, h₀] at h₂
    rw [orient_swap] at h₂
    exact h₁.not_ge (neg_pos.mp h₂).le
  have hinv : StrictMono p.symm := by
    intro i j hij
    apply hmono.lt_iff_lt.mp
    rw [p.apply_symm_apply, p.apply_symm_apply]
    exact hij
  intro i
  have hi := hinv.id_le (p i)
  simp only [id_eq, p.symm_apply_apply] at hi
  exact le_antisymm hi (hmono.id_le i)

theorem order_shift (ho : BoundaryOrder z) (p : Equiv.Perm (Fin n))
    (hp : BoundaryOrder (z ∘ p)) : ∀ i, p i = i + p 0 := by
  let q := p.trans (Equiv.addRight (-p 0))
  have he (i : Fin n) : q i + p 0 = p i := by
    change p i + -p 0 + p 0 = p i
    rw [add_assoc, neg_add_cancel, add_zero]
  have hq : BoundaryOrder ((fun i => z (i + p 0)) ∘ q) := by
    simpa only [Function.comp_def, he] using hp
  have h₀ : q 0 = 0 := add_neg_cancel _
  intro i
  exact (he i).symm.trans (congrArg (fun j => j + p 0) (order_fixed (shift_order ho _) q hq h₀ i))

theorem motion_order_cases (ho : BoundaryOrder z) (p : Equiv.Perm (Fin n))
    (hp : Motion z (z ∘ p)) :
    (∀ i, p i = i + p 0) ∨ (∀ i, p i = -i + p 0) := by
  obtain ⟨a, u, hu, hd | hd⟩ := hp
  · exact .inl (order_shift ho p (order_direct ho hu hd))
  · let q := (Equiv.neg (Fin n)).trans p
    have hq : BoundaryOrder (z ∘ q) :=
      order_direct (reflect_order ho) hu (p := a) (fun i => hd (-i))
    right
    intro i
    have h := order_shift ho q hq (-i)
    change p (- -i) = -i + p (-0) at h
    rwa [neg_neg, neg_zero] at h

end Erdos1045.Word
