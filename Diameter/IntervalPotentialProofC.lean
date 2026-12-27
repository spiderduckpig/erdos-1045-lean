module

public import Diameter.Defs
public import Diameter.IntervalPotentialChecks
public import Diameter.FiltersSelected
public import Diameter.FiltersTablesC
import Diameter.BuildAfterIntervalScoresC

@[expose] public section

namespace Erdos1045.Filters.Potential

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem bound31 : valid 31 grid31 := by decide +kernel

theorem ready31 : Ready 31 := ⟨grid31, bound31, gridCheck31⟩

theorem check31 : (selected 31).all (check 31) = true := by decide +kernel

theorem bound32 : valid 32 grid32 := by decide +kernel

theorem ready32 : Ready 32 := ⟨grid32, bound32, gridCheck32⟩

theorem check32 : (selected 32).all (check 32) = true := by decide +kernel

theorem bound33 : valid 33 grid33 := by decide +kernel

theorem ready33 : Ready 33 := ⟨grid33, bound33, gridCheck33⟩

theorem check33 : (selected 33).all (check 33) = true := by decide +kernel

theorem bound34 : valid 34 grid34 := by decide +kernel

theorem ready34 : Ready 34 := ⟨grid34, bound34, gridCheck34⟩

theorem check34 : (selected 34).all (check 34) = true := by decide +kernel

theorem bound35 : valid 35 grid35 := by decide +kernel

theorem ready35 : Ready 35 := ⟨grid35, bound35, gridCheck35⟩

theorem check35 : (selected 35).all (check 35) = true := by decide +kernel

end Erdos1045.Filters.Potential
