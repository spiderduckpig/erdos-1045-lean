module

public import Diameter.Defs
public import Diameter.IntervalPotentialChecks
public import Diameter.FiltersSelected
public import Diameter.FiltersTablesF
import Diameter.BuildAfterIntervalScoresF

@[expose] public section

namespace Erdos1045.Filters.Potential

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem bound46 : valid 46 grid46 := by decide +kernel

theorem ready46 : Ready 46 := ⟨grid46, bound46, gridCheck46⟩

theorem check46 : (selected 46).all (check 46) = true := by decide +kernel

theorem bound47 : valid 47 grid47 := by decide +kernel

theorem ready47 : Ready 47 := ⟨grid47, bound47, gridCheck47⟩

theorem check47 : (selected 47).all (check 47) = true := by decide +kernel

theorem bound48 : valid 48 grid48 := by decide +kernel

theorem ready48 : Ready 48 := ⟨grid48, bound48, gridCheck48⟩

theorem check48 : (selected 48).all (check 48) = true := by decide +kernel

theorem bound49 : valid 49 grid49 := by decide +kernel

theorem ready49 : Ready 49 := ⟨grid49, bound49, gridCheck49⟩

theorem check49 : (selected 49).all (check 49) = true := by decide +kernel

theorem bound50 : valid 50 grid50 := by decide +kernel

theorem ready50 : Ready 50 := ⟨grid50, bound50, gridCheck50⟩

theorem check50 : (selected 50).all (check 50) = true := by decide +kernel

end Erdos1045.Filters.Potential
