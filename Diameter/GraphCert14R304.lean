module

public import Diameter.GraphCert14R304Data
public import Diameter.GraphQDirectBudget

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert14R304

open Sine

set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

theorem negative : (f.qDirectBudget book).asForm.losing_lower (boxLevel 14 (23588/100000)) Z 10000000000 100000000000000 = true := by decide +kernel

theorem exclude {z : Fin 14 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,1,2,2,1,1,2,2,2])
    (hi : Function.Injective z) : F p.slotsFn < level 14 ((23588/100000:ℚ):ℝ) := by
  refine f.qExclude_direct book p hc hi (f.fits_of ?_) rfl rfl passed negative
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end]

end Erdos1045.Small.Cert14R304
