module

public import Diameter.Defs
public import Diameter.IntervalNodesA
public import Diameter.IntervalNodesB
public import Diameter.IntervalNodesC
public import Diameter.IntervalNodesD
public import Diameter.IntervalNodesE
public import Diameter.IntervalNodesF
public import Diameter.IntervalNodesG
import Diameter.BuildAfterMatrixRoot116

@[expose] public section

namespace Erdos1045.GridAngle.Ticks

theorem valid_nodes {n : ℕ} (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) :
    nodesOK (circle n) n := by
  obtain ⟨m, rfl⟩ := he
  have hlo : 8 ≤ m := by omega
  have hhi : m ≤ 63 := by omega
  interval_cases m
  · exact circle16
  · exact circle18
  · exact circle20
  · exact circle22
  · exact circle24
  · exact circle26
  · exact circle28
  · exact circle30
  · exact circle32
  · exact circle34
  · exact circle36
  · exact circle38
  · exact circle40
  · exact circle42
  · exact circle44
  · exact circle46
  · exact circle48
  · exact circle50
  · exact circle52
  · exact circle54
  · exact circle56
  · exact circle58
  · exact circle60
  · exact circle62
  · exact circle64
  · exact circle66
  · exact circle68
  · exact circle70
  · exact circle72
  · exact circle74
  · exact circle76
  · exact circle78
  · exact circle80
  · exact circle82
  · exact circle84
  · exact circle86
  · exact circle88
  · exact circle90
  · exact circle92
  · exact circle94
  · exact circle96
  · exact circle98
  · exact circle100
  · exact circle102
  · exact circle104
  · exact circle106
  · exact circle108
  · exact circle110
  · exact circle112
  · exact circle114
  · exact circle116
  · exact circle118
  · exact circle120
  · exact circle122
  · exact circle124
  · exact circle126

end Erdos1045.GridAngle.Ticks
