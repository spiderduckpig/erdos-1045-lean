module

public import Diameter.SaturationData12R81

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert12R81

open Sine

set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

set_option Elab.async false

theorem negative : (f.directBudget book).asForm.losing_lower (boxLevel 12 (25473/100000)) Z 10000000000 100000000000000 = true := by decide +kernel

theorem exclude {z : Fin 12 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,1,2,2,2,2,2])
    (hi : Function.Injective z) : F p.slotsFn < level 12 ((25473/100000:ℚ):ℝ) := by
  refine f.exclude_direct book p hc hi (f.fits_of ?_) rfl rfl passed negative
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end]

end Erdos1045.Small.Cert12R81
