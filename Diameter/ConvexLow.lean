module

public import Diameter.ConvexLowChain
public import Diameter.ConvexLowLog
public import Diameter.FourierLow
public import Diameter.ProjectionLowOrder
import Diameter.BuildAfterSecantJoint

/-!
# Matching of diameter contacts at orders twelve and fourteen

The cone bounds prevent a contact two places beyond the opposite vertex.
Hence the saturation theorem forces all opposite contacts in cyclic order.
Passing to a boundary ordering and back removes any hypothesis on the labeling.
-/

@[expose] public section

namespace Erdos1045

namespace Cone.Low

theorem ready {n : ℕ} [NeZero n] (hn : n = 12 ∨ n = 14) : Ready n (price n) := by
  intro j hj b
  obtain ⟨hl, he⟩ := legal hn hj b
  exact ⟨hl, he, fun _ hk => (direction_ok hn hj hk).1,
    fun _ hk hk' => price_spec hn hk hk', scalars hn hj b, matrices hn hj b,
    totals hn hj b⟩

theorem noLong12 : Word.NoLong 6 :=
  exclude (m := 6) (Or.inl rfl) (ready (Or.inl rfl)) lower12

theorem noLong14 : Word.NoLong 7 :=
  exclude (m := 7) (Or.inr rfl) (ready (Or.inr rfl)) lower14

end Cone.Low

theorem Optimal.perfect12 {z : Fin 12 → ℂ} (hz : Optimal z) :
    ∃ u, Cone.Perfect z u := by
  obtain ⟨u, hu, _⟩ := Cone.assignment_of_no_long (by decide : 2 ≤ 6) Cone.Low.noLong12 hz
  exact ⟨u, hu⟩

theorem Optimal.perfect14 {z : Fin 14 → ℂ} (hz : Optimal z) :
    ∃ u, Cone.Perfect z u := by
  obtain ⟨u, hu, _⟩ := Cone.assignment_of_no_long (by decide : 2 ≤ 7) Cone.Low.noLong14 hz
  exact ⟨u, hu⟩

end Erdos1045

