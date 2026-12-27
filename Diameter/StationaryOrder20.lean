module

public import Diameter.StationarySamples20
public import Diameter.StationaryDirections
public import Diameter.WordEdges
import Diameter.BuildAfterMatrixRoot20Gram

/-! # The certified balanced stationary root at order 20 -/

@[expose] public section

noncomputable section

open Metric

namespace Erdos1045.Stationary.Order20

open Grid

theorem edges_eq : edges = Word.endpoints (Word.canonical 10) := by
  apply funext
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem certificate : Certificate edges center directions precond jgrid where
  order := by decide
  size := by decide +kernel
  separation := by decide +kernel
  center := center_checked
  samples := samples_checked
  norm := norm_checked
  defect := defect_checked

set_option maxHeartbeats 3000000 in
theorem slack : checkSlack edges center = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 8000000 in
theorem nearby : Nearby directions (regular 20) :=
  nearby_of_check (terms := 70) (by decide +kernel)

theorem test : RootTest edges (regular 20) (decode center) (Grid.inverse 20 precond) :=
  certificate.rootTest nearby

theorem isolated : ∃! x, x ∈ closedBall (decode center) radius ∧
    kkt edges (regular 20) x = 0 := test.existsUnique

def root : State 20 := Classical.choose isolated.exists

theorem root_mem : root ∈ closedBall (decode center) radius :=
  (Classical.choose_spec isolated.exists).1

theorem stationary : kkt edges (regular 20) root = 0 :=
  (Classical.choose_spec isolated.exists).2

theorem canonical : Word.Canonical (m := 10) (points root) := by
  obtain ⟨hf,hi,hc⟩ := certificate.geometry nearby slack root_mem stationary
  refine ⟨hf,hi,fun i j => ?_⟩
  rw [hc i j, edges_eq]
  exact (Word.adj_iff_edgeAt (Word.anti_canonical 10) i j).symm

theorem nonsingular : Function.Bijective (jac edges (regular 20) root).mulVec :=
  test.jac_bijective root_mem

theorem unique_multipliers {y : State 20} (hy : kkt edges (regular 20) y = 0)
    (hp : points y = points root) : y = root :=
  (test.unique_multipliers root_mem stationary hy hp.symm).symm

end Erdos1045.Stationary.Order20
