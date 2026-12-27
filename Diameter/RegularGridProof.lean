module

public import Diameter.Defs
public import Diameter.RegularGridTests
public import Mathlib.Tactic.IntervalCases
import Diameter.BuildAfterSecantFamily76

@[expose] public section

namespace Erdos1045.RegularGrid

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem correct16 : correct 16 = true := by decide +kernel
theorem correct18 : correct 18 = true := by decide +kernel
theorem correct20 : correct 20 = true := by decide +kernel
theorem correct22 : correct 22 = true := by decide +kernel
theorem correct24 : correct 24 = true := by decide +kernel
theorem correct26 : correct 26 = true := by decide +kernel
theorem correct28 : correct 28 = true := by decide +kernel
theorem correct30 : correct 30 = true := by decide +kernel
theorem correct32 : correct 32 = true := by decide +kernel
theorem correct34 : correct 34 = true := by decide +kernel
theorem correct36 : correct 36 = true := by decide +kernel
theorem correct38 : correct 38 = true := by decide +kernel
theorem correct40 : correct 40 = true := by decide +kernel
theorem correct42 : correct 42 = true := by decide +kernel
theorem correct44 : correct 44 = true := by decide +kernel
theorem correct46 : correct 46 = true := by decide +kernel
theorem correct48 : correct 48 = true := by decide +kernel
theorem correct50 : correct 50 = true := by decide +kernel
theorem correct52 : correct 52 = true := by decide +kernel
theorem correct54 : correct 54 = true := by decide +kernel
theorem correct56 : correct 56 = true := by decide +kernel
theorem correct58 : correct 58 = true := by decide +kernel
theorem correct60 : correct 60 = true := by decide +kernel
theorem correct62 : correct 62 = true := by decide +kernel
theorem correct64 : correct 64 = true := by decide +kernel
theorem correct66 : correct 66 = true := by decide +kernel
theorem correct68 : correct 68 = true := by decide +kernel
theorem correct70 : correct 70 = true := by decide +kernel
theorem correct72 : correct 72 = true := by decide +kernel
theorem correct74 : correct 74 = true := by decide +kernel
theorem correct76 : correct 76 = true := by decide +kernel
theorem correct78 : correct 78 = true := by decide +kernel
theorem correct80 : correct 80 = true := by decide +kernel
theorem correct82 : correct 82 = true := by decide +kernel
theorem correct84 : correct 84 = true := by decide +kernel
theorem correct86 : correct 86 = true := by decide +kernel
theorem correct88 : correct 88 = true := by decide +kernel
theorem correct90 : correct 90 = true := by decide +kernel
theorem correct92 : correct 92 = true := by decide +kernel
theorem correct94 : correct 94 = true := by decide +kernel
theorem correct96 : correct 96 = true := by decide +kernel
theorem correct98 : correct 98 = true := by decide +kernel
theorem correct100 : correct 100 = true := by decide +kernel
theorem correct102 : correct 102 = true := by decide +kernel
theorem correct104 : correct 104 = true := by decide +kernel
theorem correct106 : correct 106 = true := by decide +kernel
theorem correct108 : correct 108 = true := by decide +kernel
theorem correct110 : correct 110 = true := by decide +kernel
theorem correct112 : correct 112 = true := by decide +kernel
theorem correct114 : correct 114 = true := by decide +kernel
theorem correct116 : correct 116 = true := by decide +kernel
theorem correct118 : correct 118 = true := by decide +kernel
theorem correct120 : correct 120 = true := by decide +kernel
theorem correct122 : correct 122 = true := by decide +kernel
theorem correct124 : correct 124 = true := by decide +kernel
theorem correct126 : correct 126 = true := by decide +kernel

theorem valid {n : ℕ} (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) :
    correct n = true := by
  have h : ∀ m : ℕ, 8 ≤ m → m ≤ 63 → correct (m+m) = true := by
    intro m hm hm'
    interval_cases m
    · exact correct16
    · exact correct18
    · exact correct20
    · exact correct22
    · exact correct24
    · exact correct26
    · exact correct28
    · exact correct30
    · exact correct32
    · exact correct34
    · exact correct36
    · exact correct38
    · exact correct40
    · exact correct42
    · exact correct44
    · exact correct46
    · exact correct48
    · exact correct50
    · exact correct52
    · exact correct54
    · exact correct56
    · exact correct58
    · exact correct60
    · exact correct62
    · exact correct64
    · exact correct66
    · exact correct68
    · exact correct70
    · exact correct72
    · exact correct74
    · exact correct76
    · exact correct78
    · exact correct80
    · exact correct82
    · exact correct84
    · exact correct86
    · exact correct88
    · exact correct90
    · exact correct92
    · exact correct94
    · exact correct96
    · exact correct98
    · exact correct100
    · exact correct102
    · exact correct104
    · exact correct106
    · exact correct108
    · exact correct110
    · exact correct112
    · exact correct114
    · exact correct116
    · exact correct118
    · exact correct120
    · exact correct122
    · exact correct124
    · exact correct126
  obtain ⟨m,rfl⟩ := he
  exact h m (by omega) (by omega)

end Erdos1045.RegularGrid
