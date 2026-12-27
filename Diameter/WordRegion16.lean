module

public import Diameter.WordRegion
public import Diameter.SecantWinner16
import Diameter.BuildAfterStationaryValue38

/-!
# The explicit sixteen-point comparison region
-/

@[expose] public section

namespace Erdos1045.Word

open Secant GridAngle

theorem layerBounds16 (z : Fin 16 → ℂ) :
    LayerBounds z ↔ Cone.alignment z (regular 16) ≤ 0.1436 ∧ Perimeter.V z 1 1 ≤ 0.0829 := by
  norm_num [LayerBounds, table, row]

theorem localizes16_iff :
    Localizes 8 ↔ ∀ z : Fin 16 → ℂ, Optimal z → BoundaryOrder z → Gauge z →
      Cone.alignment z (regular 16) ≤ 0.1436 ∧ Perimeter.V z 1 1 ≤ 0.0829 := by
  simp only [← layerBounds16]
  rfl

theorem noLong16 (h : Localizes 8) : NoLong 8 :=
  h.noLong (by decide) (by decide)

theorem angles16 : angles 16 = Order16.capAngle := by
  have h : ∀ i j : Fin 16, angleCap 16 (layer i j) = Order16.B i j := by decide +kernel
  funext i j
  exact congrArg (fun q : ℚ => (q : ℝ)) (h i j)

theorem radii16 : radii 16 = Order16.capLength := by
  have h : ∀ i j : Fin 16, radiusCap 16 (layer i j) = Order16.U i j := by decide +kernel
  funext i j
  exact congrArg (fun q : ℚ => (q : ℝ)) (h i j)

theorem region16_of_middle (h : Localizes 8)
    (hang : ∀ (z : Fin 16 → ℂ), Optimal z → BoundaryOrder z → Gauge z → LayerBounds z →
      ∀ k, 2 ≤ k → k < 8 → ∀ i, |(Cone.ratio z k i).arg| ≤ (angleCap 16 k : ℝ)) :
    Region 8 Order16.capAngle Order16.capLength Order16.tau Order16.delta := by
  have ht : (table 16).tau = Order16.tau := by decide +kernel
  have hv : (table 16).delta = Order16.delta := by decide +kernel
  rw [← angles16, ← radii16, ← ht, ← hv]
  exact h.region (by decide) (by decide)
    (fun _ hz hb _ hk hk' => At16.length hz.1 hz.injective hb.2 hk hk') hang

end Erdos1045.Word
