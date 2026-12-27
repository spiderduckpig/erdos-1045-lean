module

public import Diameter.Defs
public import Diameter.IntervalCircles
public import Diameter.IntervalProofA
public import Diameter.IntervalProofB
public import Diameter.IntervalProofC
public import Diameter.IntervalProofD
public import Diameter.IntervalProofE
public import Diameter.IntervalProofF
public import Diameter.IntervalProofG
public import Diameter.IntervalProofH
public import Diameter.IntervalProofI
public import Diameter.IntervalProofJ
public import Diameter.IntervalProofZ
import Diameter.BuildAfterWordLocalized

@[expose] public section

namespace Erdos1045.GridAngle

open Ticks

theorem verified_middle {n : ℕ} (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) :
    Verified n := by
  obtain ⟨m, rfl⟩ := he
  have hlo : 8 ≤ m := by omega
  have hhi : m ≤ 63 := by omega
  interval_cases m
  · exact middle16
  · exact middle18
  · exact middle20
  · exact middle22
  · exact middle24
  · exact middle26
  · exact middle28
  · exact middle30
  · exact middle32
  · exact middle34
  · exact middle36
  · exact middle38
  · exact middle40
  · exact middle42
  · exact middle44
  · exact middle46
  · exact middle48
  · exact middle50
  · exact middle52
  · exact middle54
  · exact middle56
  · exact middle58
  · exact middle60
  · exact middle62
  · exact middle64
  · exact middle66
  · exact middle68
  · exact middle70
  · exact middle72
  · exact middle74
  · exact middle76
  · exact middle78
  · exact middle80
  · exact middle82
  · exact middle84
  · exact middle86
  · exact middle88
  · exact middle90
  · exact middle92
  · exact middle94
  · exact middle96
  · exact middle98
  · exact middle100
  · exact middle102
  · exact middle104
  · exact middle106
  · exact middle108
  · exact middle110
  · exact middle112
  · exact middle114
  · exact middle116
  · exact middle118
  · exact middle120
  · exact middle122
  · exact middle124
  · exact middle126

/-- The angular bounds for every intermediate chord layer. -/
theorem middle {n k : ℕ} [NeZero n] {z : Fin n → ℂ}
    (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126)
    (ho : BoundaryOrder z) (hg : Word.Gauge z) (hz : Optimal z)
    (hd : Cone.alignment z (regular n) ≤ ((table n).D : ℝ))
    (he' : Perimeter.V z 1 1 ≤ ((table n).U : ℝ))
    (hk : 2 ≤ k) (hk' : k < n / 2) (i : Fin n) :
    |(Cone.ratio z k i).arg| ≤ (angleCap n k : ℝ) :=
  (verified_middle he hl hu).angle (valid_nodes he hl hu) ho hg hz hd he' hk hk' i

end Erdos1045.GridAngle
