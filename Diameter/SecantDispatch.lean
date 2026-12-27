module

public import Diameter.Defs
public import Diameter.SecantDispatchBase
public import Diameter.WordGeometry

/-!
# Passing from a classified half-order to an arbitrary even order
-/

@[expose] public section

namespace Erdos1045.Secant

namespace Through

variable {k : ℕ}

theorem orbit (h : Through k) {n : ℕ} (hl : 34 ≤ n) (hu : n ≤ 2*k)
    (he : Even n) : ∃ z : Fin n → ℂ, LargeOrbit z := by
  obtain ⟨a,ha⟩ := he
  rw [← two_mul] at ha
  subst n
  letI : NeZero a := ⟨by omega⟩
  obtain ⟨z,hz⟩ := h.description (m := a) (by omega) (by omega)
  exact ⟨z,hz.fullOrbit (by omega)⟩

end Through

end Erdos1045.Secant
