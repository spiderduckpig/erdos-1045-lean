module

public import Diameter.ProjectionPSDRowsA
public import Diameter.ProjectionPSDRowsB
public import Diameter.ProjectionPSDRowsC
public import Diameter.ProjectionPSDRowsD
public import Diameter.ProjectionPSDRowsE
public import Diameter.ProjectionPSDRowsF
public import Diameter.ProjectionPSDRowsG
public import Diameter.ProjectionPSDRowsH
public import Diameter.ProjectionPSDRowsI
public import Mathlib.Tactic.IntervalCases
import Diameter.BuildAfterMatrixRoot112Mid

@[expose] public section

namespace Erdos1045.Cone.Plain.PSD

theorem checks {n : ℕ} (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) : check n = true := by
  obtain ⟨m,rfl⟩ := he
  have hlo : 8 ≤ m := by omega
  have hhi : m ≤ 63 := by omega
  interval_cases m
  · exact check16
  · exact check18
  · exact check20
  · exact check22
  · exact check24
  · exact check26
  · exact check28
  · exact check30
  · exact check32
  · exact check34
  · exact check36
  · exact check38
  · exact check40
  · exact check42
  · exact check44
  · exact check46
  · exact check48
  · exact check50
  · exact check52
  · exact check54
  · exact check56
  · exact check58
  · exact check60
  · exact check62
  · exact check64
  · exact check66
  · exact check68
  · exact check70
  · exact check72
  · exact check74
  · exact check76
  · exact check78
  · exact check80
  · exact check82
  · exact check84
  · exact check86
  · exact check88
  · exact check90
  · exact check92
  · exact check94
  · exact check96
  · exact check98
  · exact check100
  · exact check102
  · exact check104
  · exact check106
  · exact check108
  · exact check110
  · exact check112
  · exact check114
  · exact check116
  · exact check118
  · exact check120
  · exact check122
  · exact check124
  · exact check126

end Erdos1045.Cone.Plain.PSD
