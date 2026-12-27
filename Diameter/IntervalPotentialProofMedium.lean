module

public import Diameter.Defs
public import Diameter.IntervalPotentialChecks
public import Diameter.FiltersSelected
public import Diameter.FiltersProofMedium
import Diameter.BuildAfterIntervalScoresB

@[expose] public section

namespace Erdos1045.Filters.Potential

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem bound17 : valid 17 grid17 := by decide +kernel

theorem ready17 : Ready 17 := ⟨grid17, bound17, gridCheck17⟩

theorem check17 : (selected 17).all (check 17) = true := by decide +kernel

theorem bound18 : valid 18 grid18 := by decide +kernel

theorem ready18 : Ready 18 := ⟨grid18, bound18, gridCheck18⟩

theorem check18 : (selected 18).all (check 18) = true := by decide +kernel

theorem bound19 : valid 19 grid19 := by decide +kernel

theorem ready19 : Ready 19 := ⟨grid19, bound19, gridCheck19⟩

theorem check19 : (selected 19).all (check 19) = true := by decide +kernel

theorem bound20 : valid 20 grid20 := by decide +kernel

theorem ready20 : Ready 20 := ⟨grid20, bound20, gridCheck20⟩

theorem check20 : (selected 20).all (check 20) = true := by decide +kernel

end Erdos1045.Filters.Potential

namespace Erdos1045.Filters.Sample

theorem td17_992 : TD 17 ⟨992, 4365269, 1020232, false, 2909153, 2369640⟩ :=
  Potential.ready17.prove (by decide +kernel)

theorem td20_4032 : TD 20 ⟨4032, 4406278, 1029700, false, 2486777, 2411189⟩ :=
  Potential.ready20.prove (by decide +kernel)

end Erdos1045.Filters.Sample
