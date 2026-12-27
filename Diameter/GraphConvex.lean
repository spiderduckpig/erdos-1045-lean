module

public import Diameter.Graph
public import Diameter.Convex
import Diameter.BuildAfterGraphPrefix

/-! # Crossing and counting contacts on an ordered configuration -/

@[expose] public section

namespace Erdos1045

variable {n : ℕ} {z : Fin n → ℂ}

theorem diameterGraph_thrackle (hf : Feasible z) (hi : Function.Injective z)
    (ho : BoundaryOrder z) : Thrackle (diameterGraph z) := by
  intro a b c d hab hbc hcd
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  constructor
  · rintro ⟨e, f⟩
    have h := diameter_cross hf hi (diameterGraph_adj.mp e) (diameterGraph_adj.mp f)
      hac.ne (hac.trans hcd).ne hbc.ne hbd.ne
    exact (mul_pos (ho hab hbc) (ho hab hbd)).not_gt h
  · rintro ⟨e, f⟩
    have h := diameter_cross hf hi (diameterGraph_adj.mp e) (diameterGraph_adj.mp f)
      hab.ne hac.ne hbd.ne' hcd.ne'
    rw [orient_swap (z a) (z d) (z b), orient_swap (z a) (z d) (z c), neg_mul_neg] at h
    exact (mul_pos (ho hab hbd) (ho hac hcd)).not_gt h

theorem diameterEdges_card_le (hf : Feasible z) (hi : Function.Injective z)
    (ho : BoundaryOrder z) : (diameterEdges z).card ≤ n :=
  (diameterGraph_thrackle hf hi ho).card_le

end Erdos1045
