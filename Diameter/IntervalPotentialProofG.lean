module

public import Diameter.Defs
public import Diameter.IntervalPotentialChecks
public import Diameter.FiltersSelected
public import Diameter.FiltersTablesG
import Diameter.BuildAfterIntervalProofZ

@[expose] public section

namespace Erdos1045.Filters.Potential

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem bound51 : valid 51 grid51 := by decide +kernel

theorem ready51 : Ready 51 := ⟨grid51, bound51, gridCheck51⟩

theorem check51 : (selected 51).all (check 51) = true := by decide +kernel

theorem bound52 : valid 52 grid52 := by decide +kernel

theorem ready52 : Ready 52 := ⟨grid52, bound52, gridCheck52⟩

theorem check52 : (selected 52).all (check 52) = true := by decide +kernel

theorem bound53 : valid 53 grid53 := by decide +kernel

theorem ready53 : Ready 53 := ⟨grid53, bound53, gridCheck53⟩

theorem check53 : (selected 53).all (check 53) = true := by decide +kernel

theorem bound54 : valid 54 grid54 := by decide +kernel

theorem ready54 : Ready 54 := ⟨grid54, bound54, gridCheck54⟩

theorem check54 : (selected 54).all (check 54) = true := by decide +kernel

theorem bound55 : valid 55 grid55 := by decide +kernel

theorem ready55 : Ready 55 := ⟨grid55, bound55, gridCheck55⟩

theorem check55 : (selected 55).all (check 55) = true := by decide +kernel

end Erdos1045.Filters.Potential
