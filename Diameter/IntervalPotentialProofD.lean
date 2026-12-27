module

public import Diameter.Defs
public import Diameter.IntervalPotentialChecks
public import Diameter.FiltersSelected
public import Diameter.FiltersTablesD
import Diameter.BuildAfterIntervalScoresD

@[expose] public section

namespace Erdos1045.Filters.Potential

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem bound36 : valid 36 grid36 := by decide +kernel

theorem ready36 : Ready 36 := ⟨grid36, bound36, gridCheck36⟩

theorem check36 : (selected 36).all (check 36) = true := by decide +kernel

theorem bound37 : valid 37 grid37 := by decide +kernel

theorem ready37 : Ready 37 := ⟨grid37, bound37, gridCheck37⟩

theorem check37 : (selected 37).all (check 37) = true := by decide +kernel

theorem bound38 : valid 38 grid38 := by decide +kernel

theorem ready38 : Ready 38 := ⟨grid38, bound38, gridCheck38⟩

theorem check38 : (selected 38).all (check 38) = true := by decide +kernel

theorem bound39 : valid 39 grid39 := by decide +kernel

theorem ready39 : Ready 39 := ⟨grid39, bound39, gridCheck39⟩

theorem check39 : (selected 39).all (check 39) = true := by decide +kernel

theorem bound40 : valid 40 grid40 := by decide +kernel

theorem ready40 : Ready 40 := ⟨grid40, bound40, gridCheck40⟩

theorem check40 : (selected 40).all (check 40) = true := by decide +kernel

end Erdos1045.Filters.Potential
