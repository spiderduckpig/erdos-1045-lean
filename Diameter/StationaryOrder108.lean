module

public import Diameter.StationarySamples108
public import Diameter.StationaryDirections
public import Diameter.WordEdges
import Diameter.BuildAfterSecantClose102

/-! # The certified balanced stationary root at order 108 -/

@[expose] public section

noncomputable section

open Metric

namespace Erdos1045.Stationary.Order108

open Grid

set_option maxHeartbeats 48000000 in
theorem certificate : WideCertificate edges center directions precond jgrid where
  order := by decide
  size := size_checked
  separation := separation_checked
  center := sharp_checked
  samples := samples_checked
  norm := norm_checked
  defect := defect_checked

set_option maxHeartbeats 48000000 in
theorem slack : checkSlack edges center = true :=
  fastSlack_sound (by decide +kernel)

theorem test : RootTest edges (regular 108) (decode center) (Grid.inverse 108 precond) :=
  certificate.rootTest nearby

theorem isolated : ∃! x, x ∈ closedBall (decode center) radius ∧
    kkt edges (regular 108) x = 0 := test.existsUnique

def root : State 108 := Classical.choose isolated.exists

theorem root_mem : root ∈ closedBall (decode center) radius :=
  (Classical.choose_spec isolated.exists).1

theorem stationary : kkt edges (regular 108) root = 0 :=
  (Classical.choose_spec isolated.exists).2

theorem canonical : Word.Canonical (m := 54) (points root) := by
  obtain ⟨hf,hi,hc⟩ := certificate.geometry nearby slack root_mem stationary
  refine ⟨hf,hi,fun i j => ?_⟩
  rw [hc i j, edges_eq]
  exact (Word.adj_iff_edgeAt (Word.anti_canonical 54) i j).symm

theorem nonsingular : Function.Bijective (jac edges (regular 108) root).mulVec :=
  test.jac_bijective root_mem

theorem unique_multipliers {y : State 108} (hy : kkt edges (regular 108) y = 0)
    (hp : points y = points root) : y = root :=
  (test.unique_multipliers root_mem stationary hy hp.symm).symm

end Erdos1045.Stationary.Order108
