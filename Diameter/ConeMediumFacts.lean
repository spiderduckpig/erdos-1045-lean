module

public import Diameter.FiltersRows
public import Diameter.BoxSamplesMedium
public import Diameter.BoxSamplesA
public import Diameter.IntervalPotentialProofMedium
public import Diameter.IntervalPotentialProofA
public import Diameter.IntervalFourth
public import Diameter.IntervalScoresA
public import Diameter.IntervalScoresMedium
public import Mathlib.Tactic.IntervalCases
import Diameter.BuildAfterWordJointConclusion

/-!
# Score, potential and moment tests for orders 34 through 46
-/

@[expose] public section

namespace Erdos1045.Cone.Medium

open Filters

variable {m : ℕ}

theorem target_gap (hl : 17 ≤ m) (hu : m ≤ 23) :
    ((2*m : ℕ) : ℝ)^2 * (Box.score (Word.canonical m) - (GridTrial.target (2*m) : ℝ)) <
      0.299369 := by
  interval_cases m
  · exact GridModel.gap17
  · exact GridModel.gap18
  · exact GridModel.gap19
  · exact GridModel.gap20
  · exact GridModel.gap21
  · exact GridModel.gap22
  · exact GridModel.gap23

private theorem ready (hl : 17 ≤ m) (hu : m ≤ 23) : Potential.Ready m := by
  interval_cases m
  · exact Potential.ready17
  · exact Potential.ready18
  · exact Potential.ready19
  · exact Potential.ready20
  · exact Potential.ready21
  · exact Potential.ready22
  · exact Potential.ready23

private theorem checked (hl : 17 ≤ m) (hu : m ≤ 23) :
    (selected m).all (Potential.check m) = true := by
  interval_cases m
  · exact Potential.check17
  · exact Potential.check18
  · exact Potential.check19
  · exact Potential.check20
  · exact Potential.check21
  · exact Potential.check22
  · exact Potential.check23

theorem facts [NeZero m] (hl : 17 ≤ m) (hu : m ≤ 23) (x : ℕ) : Facts m x := by
  refine ⟨?_, fun _ ha => Potential.batch (ready hl hu) (checked hl hu) ha, ?_⟩
  · intro a ha
    interval_cases m
    · exact Box.Cert.pv17 a ha
    · exact Box.Cert.pv18 a ha
    · exact Box.Cert.pv19 a ha
    · exact Box.Cert.pv20 a ha
    · exact Box.Cert.pv21 a ha
    · exact Box.Cert.pv22 a ha
    · exact Box.Cert.pv23 a ha
  · intro a ha _
    unfold extra at ha
    split at ha
    · obtain rfl := List.mem_singleton.mp ha
      exact ⟨Sample.td17_992, Sample.fourth17_992⟩
    · obtain rfl := List.mem_singleton.mp ha
      exact ⟨Sample.td20_4032, Sample.fourth20_4032⟩
    · contradiction

end Erdos1045.Cone.Medium
