module

public import Diameter.ConvexSmallCheck
public import Mathlib.Tactic.IntervalCases
import Diameter.BuildAfterSmallCert10R24Group1

@[expose] public section

namespace Erdos1045.Cone.SmallCaps

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

private theorem test16 : orderTest 16 := by decide +kernel
private theorem test18 : orderTest 18 := by decide +kernel
private theorem test20 : orderTest 20 := by decide +kernel
private theorem test22 : orderTest 22 := by decide +kernel
private theorem test24 : orderTest 24 := by decide +kernel
private theorem test26 : orderTest 26 := by decide +kernel
private theorem test28 : orderTest 28 := by decide +kernel
private theorem test30 : orderTest 30 := by decide +kernel
private theorem test32 : orderTest 32 := by decide +kernel
private theorem test34 : orderTest 34 := by decide +kernel
private theorem test36 : orderTest 36 := by decide +kernel
private theorem test38 : orderTest 38 := by decide +kernel
private theorem test40 : orderTest 40 := by decide +kernel
private theorem test42 : orderTest 42 := by decide +kernel
private theorem test44 : orderTest 44 := by decide +kernel
private theorem test46 : orderTest 46 := by decide +kernel
private theorem test48 : orderTest 48 := by decide +kernel
private theorem test50 : orderTest 50 := by decide +kernel
private theorem test52 : orderTest 52 := by decide +kernel
private theorem test54 : orderTest 54 := by decide +kernel
private theorem test56 : orderTest 56 := by decide +kernel
private theorem test58 : orderTest 58 := by decide +kernel
private theorem test60 : orderTest 60 := by decide +kernel
private theorem test62 : orderTest 62 := by decide +kernel
private theorem test64 : orderTest 64 := by decide +kernel
private theorem test66 : orderTest 66 := by decide +kernel
private theorem test68 : orderTest 68 := by decide +kernel
private theorem test70 : orderTest 70 := by decide +kernel
private theorem test72 : orderTest 72 := by decide +kernel
private theorem test74 : orderTest 74 := by decide +kernel
private theorem test76 : orderTest 76 := by decide +kernel
private theorem test78 : orderTest 78 := by decide +kernel
private theorem test80 : orderTest 80 := by decide +kernel
private theorem test82 : orderTest 82 := by decide +kernel
private theorem test84 : orderTest 84 := by decide +kernel
private theorem test86 : orderTest 86 := by decide +kernel
private theorem test88 : orderTest 88 := by decide +kernel
private theorem test90 : orderTest 90 := by decide +kernel
private theorem test92 : orderTest 92 := by decide +kernel
private theorem test94 : orderTest 94 := by decide +kernel
private theorem test96 : orderTest 96 := by decide +kernel
private theorem test98 : orderTest 98 := by decide +kernel
private theorem test100 : orderTest 100 := by decide +kernel
private theorem test102 : orderTest 102 := by decide +kernel
private theorem test104 : orderTest 104 := by decide +kernel
private theorem test106 : orderTest 106 := by decide +kernel
private theorem test108 : orderTest 108 := by decide +kernel
private theorem test110 : orderTest 110 := by decide +kernel
private theorem test112 : orderTest 112 := by decide +kernel
private theorem test114 : orderTest 114 := by decide +kernel
private theorem test116 : orderTest 116 := by decide +kernel
private theorem test118 : orderTest 118 := by decide +kernel
private theorem test120 : orderTest 120 := by decide +kernel
private theorem test122 : orderTest 122 := by decide +kernel
private theorem test124 : orderTest 124 := by decide +kernel
private theorem test126 : orderTest 126 := by decide +kernel

theorem table {n : ℕ} (hn : 16 ≤ n) (hn₁ : n ≤ 126) (he : Even n) : orderTest n := by
  obtain ⟨m,rfl⟩ := he
  have h : 8 ≤ m := by omega
  have h' : m ≤ 63 := by omega
  interval_cases m
  · exact test16
  · exact test18
  · exact test20
  · exact test22
  · exact test24
  · exact test26
  · exact test28
  · exact test30
  · exact test32
  · exact test34
  · exact test36
  · exact test38
  · exact test40
  · exact test42
  · exact test44
  · exact test46
  · exact test48
  · exact test50
  · exact test52
  · exact test54
  · exact test56
  · exact test58
  · exact test60
  · exact test62
  · exact test64
  · exact test66
  · exact test68
  · exact test70
  · exact test72
  · exact test74
  · exact test76
  · exact test78
  · exact test80
  · exact test82
  · exact test84
  · exact test86
  · exact test88
  · exact test90
  · exact test92
  · exact test94
  · exact test96
  · exact test98
  · exact test100
  · exact test102
  · exact test104
  · exact test106
  · exact test108
  · exact test110
  · exact test112
  · exact test114
  · exact test116
  · exact test118
  · exact test120
  · exact test122
  · exact test124
  · exact test126

end Erdos1045.Cone.SmallCaps
