module

public import Diameter.Defs
public import Diameter.IntervalPotentialChecks
public import Diameter.FiltersSelected
public import Diameter.FiltersTablesH
import Diameter.BuildAfterIntervalScoresG

@[expose] public section

namespace Erdos1045.Filters.Potential

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem bound56 : valid 56 grid56 := by decide +kernel

theorem ready56 : Ready 56 := ⟨grid56, bound56, gridCheck56⟩

theorem check56 : (selected 56).all (check 56) = true := by decide +kernel

theorem bound57 : valid 57 grid57 := by decide +kernel

theorem ready57 : Ready 57 := ⟨grid57, bound57, gridCheck57⟩

theorem check57 : (selected 57).all (check 57) = true := by decide +kernel

theorem bound58 : valid 58 grid58 := by decide +kernel

theorem ready58 : Ready 58 := ⟨grid58, bound58, gridCheck58⟩

theorem check58 : (selected 58).all (check 58) = true := by decide +kernel

theorem bound59 : valid 59 grid59 := by decide +kernel

theorem ready59 : Ready 59 := ⟨grid59, bound59, gridCheck59⟩

theorem check59 : (selected 59).all (check 59) = true := by decide +kernel

theorem bound60 : valid 60 grid60 := by decide +kernel

theorem ready60 : Ready 60 := ⟨grid60, bound60, gridCheck60⟩

theorem check60 : (selected 60).all (check 60) = true := by decide +kernel

end Erdos1045.Filters.Potential
