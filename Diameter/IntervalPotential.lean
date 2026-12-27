module

public import Diameter.Defs
public import Diameter.IntervalPotentialProofMedium
public import Diameter.IntervalPotentialProofA
public import Diameter.IntervalPotentialProofB
public import Diameter.IntervalPotentialProofC
public import Diameter.IntervalPotentialProofD
public import Diameter.IntervalPotentialProofE
public import Diameter.IntervalPotentialProofF
public import Diameter.IntervalPotentialProofG
public import Diameter.IntervalPotentialProofH
public import Diameter.IntervalPotentialProofI
import Diameter.BuildAfterMatrixLoser28

@[expose] public section

namespace Erdos1045.Filters.Sample

theorem ready {m : ℕ} (hl : 17 ≤ m) (hu : m ≤ 63) : Potential.Ready m := by
  interval_cases m
  · exact Potential.ready17
  · exact Potential.ready18
  · exact Potential.ready19
  · exact Potential.ready20
  · exact Potential.ready21
  · exact Potential.ready22
  · exact Potential.ready23
  · exact Potential.ready24
  · exact Potential.ready25
  · exact Potential.ready26
  · exact Potential.ready27
  · exact Potential.ready28
  · exact Potential.ready29
  · exact Potential.ready30
  · exact Potential.ready31
  · exact Potential.ready32
  · exact Potential.ready33
  · exact Potential.ready34
  · exact Potential.ready35
  · exact Potential.ready36
  · exact Potential.ready37
  · exact Potential.ready38
  · exact Potential.ready39
  · exact Potential.ready40
  · exact Potential.ready41
  · exact Potential.ready42
  · exact Potential.ready43
  · exact Potential.ready44
  · exact Potential.ready45
  · exact Potential.ready46
  · exact Potential.ready47
  · exact Potential.ready48
  · exact Potential.ready49
  · exact Potential.ready50
  · exact Potential.ready51
  · exact Potential.ready52
  · exact Potential.ready53
  · exact Potential.ready54
  · exact Potential.ready55
  · exact Potential.ready56
  · exact Potential.ready57
  · exact Potential.ready58
  · exact Potential.ready59
  · exact Potential.ready60
  · exact Potential.ready61
  · exact Potential.ready62
  · exact Potential.ready63

theorem checked {m : ℕ} (hl : 17 ≤ m) (hu : m ≤ 63) :
    (selected m).all (Potential.check m) = true := by
  interval_cases m
  · exact Potential.check17
  · exact Potential.check18
  · exact Potential.check19
  · exact Potential.check20
  · exact Potential.check21
  · exact Potential.check22
  · exact Potential.check23
  · exact Potential.check24
  · exact Potential.check25
  · exact Potential.check26
  · exact Potential.check27
  · exact Potential.check28
  · exact Potential.check29
  · exact Potential.check30
  · exact Potential.check31
  · exact Potential.check32
  · exact Potential.check33
  · exact Potential.check34
  · exact Potential.check35
  · exact Potential.check36
  · exact Potential.check37
  · exact Potential.check38
  · exact Potential.check39
  · exact Potential.check40
  · exact Potential.check41
  · exact Potential.check42
  · exact Potential.check43
  · exact Potential.check44
  · exact Potential.check45
  · exact Potential.check46
  · exact Potential.check47
  · exact Potential.check48
  · exact Potential.check49
  · exact Potential.check50
  · exact Potential.check51
  · exact Potential.check52
  · exact Potential.check53
  · exact Potential.check54
  · exact Potential.check55
  · exact Potential.check56
  · exact Potential.check57
  · exact Potential.check58
  · exact Potential.check59
  · exact Potential.check60
  · exact Potential.check61
  · exact Potential.check62
  · exact Potential.check63

/-- Potential and dispersion bounds for the selected antiperiodic sign words. -/
theorem td {m : ℕ} [NeZero m] (hl : 17 ≤ m) (hu : m ≤ 63)
    {a : Sample} (ha : a ∈ selected m) : TD m a :=
  Potential.batch (ready hl hu) (checked hl hu) ha

end Erdos1045.Filters.Sample
