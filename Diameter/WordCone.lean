module

public import Diameter.WordGlobal
public import Diameter.ConePolygon

/-!
# Applying the entropy and alignment bounds
-/

@[expose] public section

namespace Erdos1045.Word

open scoped Fin.NatCast

variable {m : ℕ} [NeZero m]

theorem NoLong.of_alignment (hm : 8 ≤ m)
    (h : ∀ x : Fin (2 * m) → ℂ, Optimal x → BoundaryOrder x → Gauge x →
      Perimeter.V x 1 1 ≤ 0.09 ∧ ((2 * m : ℕ) : ℝ) * Cone.alignment x (regular (2 * m)) ≤ 9.5) :
    NoLong m := by
  intro x hx hb hg i j hij
  obtain ⟨hu, hd⟩ := h x hx hb hg
  have he : (m : Fin (2 * m)) = half m :=
    Fin.ext (Fin.val_cast_of_lt (by omega))
  refine lt_of_le_of_ne (hx.1 i j) (Cone.no_long_contact hm hx.1 hx.injective hb
    norm_regular ?_ hu hd hij)
  intro k
  rw [he, regular_add_half]

end Erdos1045.Word
