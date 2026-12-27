module

public import Diameter.Defs
public import Diameter.IntervalPotentialChecks
public import Diameter.FiltersSelected
public import Diameter.FiltersTablesB
import Diameter.BuildAfterSmallCert10R9Group1

@[expose] public section

namespace Erdos1045.Filters.Potential

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem bound26 : valid 26 grid26 := by decide +kernel

theorem ready26 : Ready 26 := ⟨grid26, bound26, gridCheck26⟩

theorem check26 : (selected 26).all (check 26) = true := by decide +kernel

theorem bound27 : valid 27 grid27 := by decide +kernel

theorem ready27 : Ready 27 := ⟨grid27, bound27, gridCheck27⟩

theorem check27 : (selected 27).all (check 27) = true := by decide +kernel

theorem bound28 : valid 28 grid28 := by decide +kernel

theorem ready28 : Ready 28 := ⟨grid28, bound28, gridCheck28⟩

theorem check28 : (selected 28).all (check 28) = true := by decide +kernel

theorem bound29 : valid 29 grid29 := by decide +kernel

theorem ready29 : Ready 29 := ⟨grid29, bound29, gridCheck29⟩

theorem check29 : (selected 29).all (check 29) = true := by decide +kernel

theorem bound30 : valid 30 grid30 := by decide +kernel

theorem ready30 : Ready 30 := ⟨grid30, bound30, gridCheck30⟩

theorem check30 : (selected 30).all (check 30) = true := by decide +kernel

end Erdos1045.Filters.Potential
