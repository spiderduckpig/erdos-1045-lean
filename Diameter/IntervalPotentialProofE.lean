module

public import Diameter.Defs
public import Diameter.IntervalPotentialChecks
public import Diameter.FiltersSelected
public import Diameter.FiltersTablesE
import Diameter.BuildAfterIntervalScoresE

@[expose] public section

namespace Erdos1045.Filters.Potential

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem bound41 : valid 41 grid41 := by decide +kernel

theorem ready41 : Ready 41 := ⟨grid41, bound41, gridCheck41⟩

theorem check41 : (selected 41).all (check 41) = true := by decide +kernel

theorem bound42 : valid 42 grid42 := by decide +kernel

theorem ready42 : Ready 42 := ⟨grid42, bound42, gridCheck42⟩

theorem check42 : (selected 42).all (check 42) = true := by decide +kernel

theorem bound43 : valid 43 grid43 := by decide +kernel

theorem ready43 : Ready 43 := ⟨grid43, bound43, gridCheck43⟩

theorem check43 : (selected 43).all (check 43) = true := by decide +kernel

theorem bound44 : valid 44 grid44 := by decide +kernel

theorem ready44 : Ready 44 := ⟨grid44, bound44, gridCheck44⟩

theorem check44 : (selected 44).all (check 44) = true := by decide +kernel

theorem bound45 : valid 45 grid45 := by decide +kernel

theorem ready45 : Ready 45 := ⟨grid45, bound45, gridCheck45⟩

theorem check45 : (selected 45).all (check 45) = true := by decide +kernel

end Erdos1045.Filters.Potential
