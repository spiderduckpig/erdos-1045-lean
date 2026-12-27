module

public import Diameter.SmallSixCost
public import Diameter.GraphOptimal

@[expose] public section

noncomputable section

namespace Erdos1045.Small

/-- One diameter endpoint sees all three opposite vertices of the hexagon. -/
theorem exists_hub : ∃ z : Sites, Optimal z ∧ BoundaryOrder z ∧ Hub z := by
  obtain ⟨z,hz,ho⟩ := exists_optimal_boundaryOrder 6 (by decide)
  obtain ⟨i,h2,h3,h4⟩ := hz.six_hub ho (side_strict hz ho)
  refine ⟨_,turn_opt hz i,turn_order ho i,?_⟩
  unfold Hub contact turn
  simpa using And.intro h2 (And.intro h3 h4)

theorem M_six_of_costs (hc : HubCosts) : M 6 = 2^33 * (2-Real.sqrt 3)^9 := by
  obtain ⟨z,hz,ho,hh⟩ := exists_hub
  exact le_antisymm (hz.2.symm.le.trans (hc.bound hz ho hh)) six_lower

end Erdos1045.Small
