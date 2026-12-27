module

public import Diameter.WordGridRegion
public import Diameter.WordCheckAngles
public import Diameter.ConeDualStep
public import Diameter.GraphConstants
public import Diameter.RegularGrid
public import Diameter.FourierExtract
public import Diameter.FourierReplay16
public import Diameter.FourierReplay18
public import Diameter.SecantRectangle
public import Diameter.ProjectionPSDSound
public import Diameter.ProjectionPSDRowsA
public import Diameter.IntervalPrice16
public import Diameter.SecantRadius
public import Diameter.IntervalProofA
public import Diameter.IntervalCircles
import Diameter.BuildAfterStationaryValue120

/-!
# Localization at the nine even orders from sixteen to thirty-two

The common grid and the three numerical certificates at each order suffice
for both the localization budgets and the bounds on all intermediate chords.
-/

@[expose] public section

namespace Erdos1045.Cone.Plain.Targeted

open Perimeter RegularGrid Spectral.Prices

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem tests {m : ℕ} [NeZero m] (hl : 8 ≤ m) (hu : m ≤ 16) :
    Box.score (Word.canonical m) ≤ (scoreCap (2 * m) : ℝ) ∧
    replay (2 * m) = true ∧ PSD.check (2 * m) = true ∧ GridAngle.Ticks.Verified (2 * m) := by
  interval_cases m
  · exact ⟨score16,
      replay16, PSD.check16, GridAngle.Ticks.middle16⟩
  · exact ⟨score_cap_grid (m := 9) (by decide) GridModel.gridCheck9 (by decide +kernel),
      replay18, PSD.check18, GridAngle.Ticks.middle18⟩
  · exact ⟨score_cap_grid (m := 10) (by decide) GridModel.gridCheck10 (by decide +kernel),
      replay20, PSD.check20, GridAngle.Ticks.middle20⟩
  · exact ⟨score22,
      replay22, PSD.check22, GridAngle.Ticks.middle22⟩
  · exact ⟨score_cap_grid (m := 12) (by decide) GridModel.gridCheck12 (by decide +kernel),
      replay24, PSD.check24, GridAngle.Ticks.middle24⟩
  · exact ⟨score_cap_grid (m := 13) (by decide) GridModel.gridCheck13 (by decide +kernel),
      replay26, PSD.check26, GridAngle.Ticks.middle26⟩
  · exact ⟨score_cap_grid (m := 14) (by decide) GridModel.gridCheck14 (by decide +kernel),
      replay28, PSD.check28, GridAngle.Ticks.middle28⟩
  · exact ⟨score_cap_grid (m := 15) (by decide) GridModel.gridCheck15 (by decide +kernel),
      replay30, PSD.check30, GridAngle.Ticks.middle30⟩
  · exact ⟨score_cap_grid (m := 16) (by decide) GridModel.gridCheck16 (by decide +kernel),
      replay32, PSD.check32, GridAngle.Ticks.middle32⟩

private theorem rectangles {n : ℕ} (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126)
    (hr : replay n = true) : Rectangles n := by
  have hg : GridValid n :=
    ⟨fun _ hj => Ticks.two_holds (S_spec he hl hu hj),
      fun _ hj => Ticks.two_holds (C_spec he hl hu hj),
      fun _ hj => S_pos he hl hu hj⟩
  intro j hj b k hk
  obtain ⟨hw, hb, hc⟩ := replay_get hr hj b hk
  exact Secant.Rectangle.sound (x_holds _ _ _) (i_holds _ _ _)
    (e_holds (by omega) hg hw _) (t_holds (by omega) hg hw _ b)
    (radius_holds hg hk _) (height_holds hb) hc

private theorem matrices {n : ℕ} [NeZero n] (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126)
    (hp : PSD.check n = true) : Matrices n := by
  have hg : PSD.Grid n :=
    ⟨fun _ hh _ hk => A_spec he hl hu hh hk, fun _ hh _ hk => B_spec he hl hu hh hk,
      fun _ hh => G_spec he hl hu hh⟩
  exact fun _ hj b => PSD.sound hl hu hg hp hj b

end Erdos1045.Cone.Plain.Targeted

namespace Erdos1045.Word

open Cone Cone.Plain

theorem local_target {m : ℕ} [NeZero m] (hl : 8 ≤ m) (hu : m ≤ 16)
    (hb : ∀ s : Fin (2 * m) → Bool, Anti s → Box.score s ≤ Box.score (canonical m)) :
    Localizes m ∧ GridRegion m := by
  have he := even_two_mul m
  have hl' : 16 ≤ 2 * m := by omega
  have hu' : 2 * m ≤ 126 := by omega
  obtain ⟨hc, hr, hp, hv⟩ := Targeted.tests hl hu
  have hg : GridChecks (2 * m) :=
    ⟨fun _ hk hk' => RegularGrid.price_spec he hl' hu' hk hk',
      constants1_spec hl' hu' he, constants2_spec hl' hu' he⟩
  have h := localizes_of_numeric hl' hu' Dual.step hb hg
    (Targeted.rectangles he hl' hu' hr) (Targeted.matrices he hl' hu' hp)
    (fun _ hj b => prices_of_le he hl' hu' hj b hc)
  refine ⟨h, h.region hl (by omega) ?_ ?_⟩
  · exact fun _ hz hb' _ hk hk' => Secant.magnitude hl (by omega) hz hb'.2 hk hk'
  · intro z hz ho hg' hb' k hk hk' i
    exact hv.angle (GridAngle.Ticks.valid_nodes he hl' hu') ho hg' hz hb'.1 hb'.2 hk (by omega) i

end Erdos1045.Word
