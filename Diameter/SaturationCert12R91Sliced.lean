module

public import Diameter.SaturationCert12R91Slice6

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert12R91

open Sine

set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

def spec : Slice.Spec := (((approxR0+approxR20)+approxR40)+approxR60)+(approxA0+approxA20)+approxC0

theorem certified : Slice.Covers (f.directBudget book) spec :=
  f.directCover book (((partR0.append partR20).append partR40).append partR60) (partA0.append partA20) partC0

theorem negative_sliced : certified.form.losing_lower (boxLevel 12 (25473/100000)) Z 10000000000 100000000000000 = true := by
  decide +kernel

theorem exclude_sliced {z : Fin 12 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,1,1,1,1,1,2,2,2])
    (hi : Function.Injective z) : F p.slotsFn < level 12 ((25473/100000:ℚ):ℝ) := by
  refine f.exclude_slice book p hc hi (f.fits_of ?_) rfl rfl passed certified negative_sliced
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end]

end Erdos1045.Small.Cert12R91
