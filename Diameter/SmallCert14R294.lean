module

public import Diameter.SmallCert14R294Group7

@[expose] public section

noncomputable section

namespace Erdos1045.Small.Cert14R294

open Sine

set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

def spec : Slice.Spec := ((((approxR0+approxR20)+approxR40)+approxR60)+approxR80)+(approxA0+approxA20)+approxC0

theorem certified : Slice.Covers (f.qDirectBudget book) spec :=
  f.qCover book ((((sliceR0.append sliceR20).append sliceR40).append sliceR60).append sliceR80) (sliceA0.append sliceA20) sliceC0

theorem negative_sliced : certified.form.losing_lower (boxLevel 14 (23588/100000)) Z 10000000000 100000000000000 = true := by decide +kernel

theorem exclude_sliced {z : Fin 14 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,1,2,1,1,2,2,2,2])
    (hi : Function.Injective z) : F p.slotsFn < level 14 ((23588/100000:ℚ):ℝ) := by
  refine f.qExclude_slice book p hc hi (f.fits_of ?_) rfl rfl passed certified negative_sliced
  intro i h
  interval_cases i <;> norm_num [f,coord,ref,p.t_zero,p.t_end]

end Erdos1045.Small.Cert14R294
