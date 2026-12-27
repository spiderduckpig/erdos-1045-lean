module

public import Diameter.SmallCert10R27Group2
import Diameter.BuildAfterStationaryGrid60

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert10R27

open Sine

set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

def spec : Slice.Spec := (approxR0+approxR20)+(approxA0+approxA20)+approxC0

theorem certified : Slice.Covers (f.directBudget book) spec :=
  f.directCover book (partR0.append partR20) (partA0.append partA20) partC0

theorem negative : certified.form.losing_lower (boxLevel 10 (22469/100000)) Z 10000000000 100000000000000 = true := by
  decide +kernel

theorem exclude {z : Fin 10 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,1,1,1,2,2,2])
    (hi : Function.Injective z) : F p.slotsFn < level 10 ((22469/100000:ℚ):ℝ) := by
  refine f.exclude_slice book p hc hi (f.fits_of ?_) rfl rfl passed certified negative
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end]

end Erdos1045.Small.Cert10R27
