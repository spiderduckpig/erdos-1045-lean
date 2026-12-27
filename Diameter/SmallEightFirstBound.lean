module

public import Diameter.SmallEightFirst
public import Diameter.SmallExtra
import Diameter.BuildAfterStationaryGrid8

@[expose] public section

noncomputable section

namespace Erdos1045.Small.EightFirst

open Sine Box

theorem supports {z : Fin 8 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,1,6]) :
    f.Supports p [1,1,6] := by
  refine ⟨hc,f.fits_of ?_,test_key,rfl,rfl⟩
  obtain ⟨h₁,h₂⟩ := Frame.triangle p hc rfl
  change p.t 1 = Real.pi/3 at h₁
  change p.t 2 = 2*Real.pi/3 at h₂
  intro i hi
  interval_cases i <;> norm_num [f,coord,t,h₁,h₂,p.t_zero,p.t_end]

theorem threshold : (exactRat (-11)).x ≤ level 8 ((2235/10000:ℚ):ℝ) := by
  rw [← boxLevel_x]
  exact Box.le_sound (by decide +kernel)

theorem exclude {z : Fin 8 → ℂ} (p : Chart z) (hc : List.ofFn p.c = [1,1,6])
    (hi : Function.Injective z) : F p.slotsFn < level 8 ((2235/10000:ℚ):ℝ) := by
  have h := supports p hc
  have hu := h.rows_upper test_rows hi
  exact (hu.trans_lt (BForm.losing_sound test_ok _ _
    (Span.remainder_nonneg _ _ h.valid))).trans_le threshold

end Erdos1045.Small.EightFirst
