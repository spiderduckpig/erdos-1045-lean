module

public import Diameter.Defs
public import Diameter.IntervalPotentialChecks
public import Diameter.FiltersSelected
public import Diameter.FiltersTablesI
import Diameter.BuildAfterStationarySamples90Part01

@[expose] public section

namespace Erdos1045.Filters.Potential

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem bound61 : valid 61 grid61 := by decide +kernel

theorem ready61 : Ready 61 := ⟨grid61, bound61, gridCheck61⟩

theorem check61 : (selected 61).all (check 61) = true := by decide +kernel

theorem bound62 : valid 62 grid62 := by decide +kernel

theorem ready62 : Ready 62 := ⟨grid62, bound62, gridCheck62⟩

theorem check62 : (selected 62).all (check 62) = true := by decide +kernel

theorem bound63 : valid 63 grid63 := by decide +kernel

theorem ready63 : Ready 63 := ⟨grid63, bound63, gridCheck63⟩

theorem check63 : (selected 63).all (check 63) = true := by decide +kernel

end Erdos1045.Filters.Potential
