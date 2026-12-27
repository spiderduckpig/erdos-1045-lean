module

public import Diameter.Defs
public import Diameter.WordGridRegion
public import Diameter.WordCheckAngles
public import Diameter.ConeDualStep
public import Diameter.GraphConstants
public import Diameter.RegularGrid
public import Diameter.FourierExtract
public import Diameter.SecantRectangle
public import Diameter.ProjectionPSDSound
public import Diameter.ProjectionPSDCheck
public import Diameter.IntervalPrice16
public import Diameter.SecantRadius
public import Diameter.IntervalFast
public import Diameter.FiltersProofMedium
public import Diameter.IntervalCircles

/-!
# Localization from individual numerical estimates

The angular and matrix estimates may be supplied one order at a time.
-/

@[expose] public section

namespace Erdos1045.Cone.Plain.PerimeterGrid

open Perimeter RegularGrid Spectral.Prices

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

end Erdos1045.Cone.Plain.PerimeterGrid

namespace Erdos1045.Word

open Cone Cone.Plain

/-- Localize a single order from its score, scalar, matrix and angle certificates. -/
theorem perimeter_local {m : ℕ} [NeZero m] (hl : 8 ≤ m) (hu : m ≤ 63)
    (hb : ∀ s : Fin (2 * m) → Bool, Anti s → Box.score s ≤ Box.score (canonical m))
    (hc : Box.score (canonical m) ≤ (scoreCap (2 * m) : ℝ))
    (hr : Spectral.Prices.replay (2 * m) = true) (hp : PSD.check (2 * m) = true)
    (hv : GridAngle.Ticks.Verified (2 * m)) : Localizes m ∧ GridRegion m := by
  have he := even_two_mul m
  have hl' : 16 ≤ 2 * m := by omega
  have hu' : 2 * m ≤ 126 := by omega
  have hg : GridChecks (2 * m) :=
    ⟨fun _ hk hk' => RegularGrid.price_spec he hl' hu' hk hk',
      constants1_spec hl' hu' he, constants2_spec hl' hu' he⟩
  have h := localizes_of_numeric hl' hu' Dual.step hb hg
    (PerimeterGrid.rectangles he hl' hu' hr) (PerimeterGrid.matrices he hl' hu' hp)
    (fun _ hj b => prices_of_le he hl' hu' hj b hc)
  refine ⟨h, h.region hl hu ?_ ?_⟩
  · exact fun _ hz hb' _ hk hk' => Secant.magnitude hl hu hz hb'.2 hk hk'
  · intro z hz ho hg' hb' k hk hk' i
    exact hv.angle (GridAngle.Ticks.valid_nodes he hl' hu') ho hg' hz hb'.1 hb'.2 hk (by omega) i

end Erdos1045.Word
