module

public import Diameter.Defs
public import Diameter.IntervalPotentialChecks
public import Diameter.FiltersSelected
public import Diameter.FiltersTablesA
import Diameter.BuildAfterConvexLowBounds

@[expose] public section

namespace Erdos1045.Filters.Potential

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem bound21 : valid 21 grid21 := by decide +kernel

theorem ready21 : Ready 21 := ⟨grid21, bound21, gridCheck21⟩

theorem check21 : (selected 21).all (check 21) = true := by decide +kernel

theorem bound22 : valid 22 grid22 := by decide +kernel

theorem ready22 : Ready 22 := ⟨grid22, bound22, gridCheck22⟩

theorem check22 : (selected 22).all (check 22) = true := by decide +kernel

theorem bound23 : valid 23 grid23 := by decide +kernel

theorem ready23 : Ready 23 := ⟨grid23, bound23, gridCheck23⟩

theorem check23 : (selected 23).all (check 23) = true := by decide +kernel

theorem bound24 : valid 24 grid24 := by decide +kernel

theorem ready24 : Ready 24 := ⟨grid24, bound24, gridCheck24⟩

theorem check24 : (selected 24).all (check 24) = true := by decide +kernel

theorem bound25 : valid 25 grid25 := by decide +kernel

theorem ready25 : Ready 25 := ⟨grid25, bound25, gridCheck25⟩

theorem check25 : (selected 25).all (check 25) = true := by decide +kernel

end Erdos1045.Filters.Potential
