module

public import Diameter.FourierReplay16
public import Diameter.FourierReplay18
public import Diameter.FourierReplay42
public import Diameter.FourierReplay58
public import Diameter.FourierReplay70
public import Diameter.FourierReplay82
public import Diameter.FourierReplay92
public import Diameter.FourierReplay102
public import Diameter.FourierReplay110
public import Diameter.FourierReplay118
public import Diameter.FourierReplay126
public import Mathlib.Tactic.IntervalCases
import Diameter.BuildAfterMatrixLoser24

@[expose] public section

namespace Erdos1045.Spectral.Prices

set_option maxHeartbeats 1000000 in
theorem replay_all {n : ℕ} (hn : 16 ≤ n) (hu : n ≤ 126) (he : Even n) :
    replay n = true := by
  obtain ⟨m,rfl⟩ := he
  have hm : 8 ≤ m := by omega
  have hm' : m ≤ 63 := by omega
  interval_cases m
  · exact replay16
  · exact replay18
  · exact replay20
  · exact replay22
  · exact replay24
  · exact replay26
  · exact replay28
  · exact replay30
  · exact replay32
  · exact replay34
  · exact replay36
  · exact replay38
  · exact replay40
  · exact replay42
  · exact replay44
  · exact replay46
  · exact replay48
  · exact replay50
  · exact replay52
  · exact replay54
  · exact replay56
  · exact replay58
  · exact replay60
  · exact replay62
  · exact replay64
  · exact replay66
  · exact replay68
  · exact replay70
  · exact replay72
  · exact replay74
  · exact replay76
  · exact replay78
  · exact replay80
  · exact replay82
  · exact replay84
  · exact replay86
  · exact replay88
  · exact replay90
  · exact replay92
  · exact replay94
  · exact replay96
  · exact replay98
  · exact replay100
  · exact replay102
  · exact replay104
  · exact replay106
  · exact replay108
  · exact replay110
  · exact replay112
  · exact replay114
  · exact replay116
  · exact replay118
  · exact replay120
  · exact replay122
  · exact replay124
  · exact replay126

end Erdos1045.Spectral.Prices
