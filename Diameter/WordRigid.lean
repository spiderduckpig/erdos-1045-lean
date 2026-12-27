module

public import Diameter.RegularRigidity
import Diameter.BuildAfterConvexForce

/-!
# Labeled distances and rigid motions of the plane

Normalizing two distinct sites to zero and one determines every real
part and every product of two imaginary parts. Thus a single choice
between the identity and conjugation works for the whole list.
-/

@[expose] public section

namespace Erdos1045.Word

open scoped ComplexConjugate

variable {ι : Type*} {z w : ι → ℂ} {a b : ι}

/-- Equality of the complete labeled distance matrices. -/
def SameDistances (z w : ι → ℂ) : Prop := ∀ i j, ‖w i - w j‖ = ‖z i - z j‖

/-- A plane rigid motion, with either orientation, sends `z` to `w`. -/
def Motion (z w : ι → ℂ) : Prop :=
  ∃ p u : ℂ, ‖u‖ = 1 ∧
    ((∀ i, w i = p + u * z i) ∨ (∀ i, w i = p + u * conj (z i)))

theorem Motion.sameDistances (h : Motion z w) : SameDistances z w := by
  obtain ⟨p, u, hu, h | h⟩ := h
  · intro i j
    rw [h i, h j, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, hu, one_mul]
  · intro i j
    rw [h i, h j, add_sub_add_left_eq_sub, ← mul_sub, ← map_sub, norm_mul, hu, one_mul,
      Complex.norm_conj]

theorem SameDistances.motion (h : SameDistances z w) (hne : z b ≠ z a) : Motion z w := by
  obtain ⟨u, p, hu, hd | hd⟩ := rigid_of_norm_sub_eq hne h
  · exact ⟨p, u, hu, .inl (fun i => (hd i).trans (add_comm _ _))⟩
  · exact ⟨p, u, hu, .inr (fun i => (hd i).trans (add_comm _ _))⟩

theorem SameDistances.normalize (h : SameDistances z w) (hne : z b ≠ z a) :
    (∀ i, (w i - w a) / (w b - w a) = (z i - z a) / (z b - z a)) ∨
    (∀ i, (w i - w a) / (w b - w a) = conj ((z i - z a) / (z b - z a))) := by
  obtain ⟨p, u, hu, he⟩ := h.motion hne
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  rcases he with he | he
  · left
    intro i
    simp only [he, add_sub_add_left_eq_sub, ← mul_sub, mul_div_mul_left _ _ hn]
  · right
    intro i
    simp only [he, add_sub_add_left_eq_sub, ← mul_sub, mul_div_mul_left _ _ hn, map_div₀, map_sub]

end Erdos1045.Word
