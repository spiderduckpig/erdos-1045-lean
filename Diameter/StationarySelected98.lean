module

public import Diameter.StationarySelected
public import Diameter.StationaryAngles98
public import Diameter.StationaryValue98
import Diameter.BuildAfterStationarySelected96

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary.Order98

/-- Selection by the stationary equations at order 98. -/
def reference : Selected 49 where
  center := center
  root := root
  tight := root_tight
  stationary := by rw [← edges_eq]; exact stationary
  unique := by
    intro y hy hf
    rw [← edges_eq] at hf
    exact isolated.unique ⟨hy,hf⟩ ⟨root_mem,stationary⟩
  nonsingular := by rw [← edges_eq]; exact nonsingular
  unique_multipliers := by
    intro y hy hp
    rw [← edges_eq] at hy
    exact unique_multipliers hy hp
  canonical := canonical
  positive := multipliers_pos
  rotations := rotations
  energy_le := energy_le
  log_bounds := value_bounds

theorem reference_root : reference.root = root := rfl

theorem reference_value : reference.value = Δ (points root) := rfl

end Erdos1045.Stationary.Order98
