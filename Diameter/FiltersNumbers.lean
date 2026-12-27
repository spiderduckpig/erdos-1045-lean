module

public import Diameter.FiltersRates
import Diameter.BuildAfterMatrixRoot64Part1

@[expose] public section

namespace Erdos1045.Filters

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def multiplier : ℕ → ℚ × ℚ
  | 34 => (0.2264, 0.4698)
  | 36 => (0.2274, 0.4736)
  | 38 => (0.2284, 0.477)
  | 40 => (0.2293, 0.4802)
  | 42 => (0.2301, 0.4831)
  | 44 => (0.2308, 0.4857)
  | 46 => (0.2315, 0.4882)
  | 48 => (0.2322, 0.4905)
  | 50 => (0.2328, 0.4926)
  | 52 => (0.2334, 0.4946)
  | 54 => (0.2339, 0.4965)
  | 56 => (0.2344, 0.4983)
  | 58 => (0.2349, 0.5)
  | 60 => (0.2353, 0.5015)
  | 62 => (0.2357, 0.503)
  | 64 => (0.2361, 0.5044)
  | 66 => (0.2365, 0.5058)
  | 68 => (0.2369, 0.5071)
  | 70 => (0.2372, 0.5083)
  | 72 => (0.2375, 0.5094)
  | 74 => (0.2378, 0.5105)
  | 76 => (0.2381, 0.5116)
  | 78 => (0.2384, 0.5126)
  | 80 => (0.2387, 0.5136)
  | 82 => (0.2389, 0.5145)
  | 84 => (0.2391, 0.5154)
  | 86 => (0.2394, 0.5163)
  | 88 => (0.2396, 0.5171)
  | 90 => (0.2398, 0.5179)
  | 92 => (0.24, 0.5186)
  | 94 => (0.2402, 0.5194)
  | 96 => (0.2404, 0.5201)
  | 98 => (0.2406, 0.5208)
  | 100 => (0.2408, 0.5215)
  | 102 => (0.2409, 0.5221)
  | 104 => (0.2411, 0.5227)
  | 106 => (0.2413, 0.5233)
  | 108 => (0.2414, 0.5239)
  | 110 => (0.2415, 0.5245)
  | 112 => (0.2417, 0.525)
  | 114 => (0.2418, 0.5256)
  | 116 => (0.242, 0.5261)
  | 118 => (0.2421, 0.5266)
  | 120 => (0.2422, 0.5271)
  | 122 => (0.2423, 0.5276)
  | 124 => (0.2425, 0.5281)
  | 126 => (0.2426, 0.5285)
  | _ => (0, 0)

private theorem rates17 : Rates.check 34
    (multiplier 34).1 (multiplier 34).2 = true := by decide +kernel

private theorem rates18 : Rates.check 36
    (multiplier 36).1 (multiplier 36).2 = true := by decide +kernel

private theorem rates19 : Rates.check 38
    (multiplier 38).1 (multiplier 38).2 = true := by decide +kernel

private theorem rates20 : Rates.check 40
    (multiplier 40).1 (multiplier 40).2 = true := by decide +kernel

private theorem rates21 : Rates.check 42
    (multiplier 42).1 (multiplier 42).2 = true := by decide +kernel

private theorem rates22 : Rates.check 44
    (multiplier 44).1 (multiplier 44).2 = true := by decide +kernel

private theorem rates23 : Rates.check 46
    (multiplier 46).1 (multiplier 46).2 = true := by decide +kernel

private theorem rates24 : Rates.check 48
    (multiplier 48).1 (multiplier 48).2 = true := by decide +kernel

private theorem rates25 : Rates.check 50
    (multiplier 50).1 (multiplier 50).2 = true := by decide +kernel

private theorem rates26 : Rates.check 52
    (multiplier 52).1 (multiplier 52).2 = true := by decide +kernel

private theorem rates27 : Rates.check 54
    (multiplier 54).1 (multiplier 54).2 = true := by decide +kernel

private theorem rates28 : Rates.check 56
    (multiplier 56).1 (multiplier 56).2 = true := by decide +kernel

private theorem rates29 : Rates.check 58
    (multiplier 58).1 (multiplier 58).2 = true := by decide +kernel

private theorem rates30 : Rates.check 60
    (multiplier 60).1 (multiplier 60).2 = true := by decide +kernel

private theorem rates31 : Rates.check 62
    (multiplier 62).1 (multiplier 62).2 = true := by decide +kernel

private theorem rates32 : Rates.check 64
    (multiplier 64).1 (multiplier 64).2 = true := by decide +kernel

private theorem rates33 : Rates.check 66
    (multiplier 66).1 (multiplier 66).2 = true := by decide +kernel

private theorem rates34 : Rates.check 68
    (multiplier 68).1 (multiplier 68).2 = true := by decide +kernel

private theorem rates35 : Rates.check 70
    (multiplier 70).1 (multiplier 70).2 = true := by decide +kernel

private theorem rates36 : Rates.check 72
    (multiplier 72).1 (multiplier 72).2 = true := by decide +kernel

private theorem rates37 : Rates.check 74
    (multiplier 74).1 (multiplier 74).2 = true := by decide +kernel

private theorem rates38 : Rates.check 76
    (multiplier 76).1 (multiplier 76).2 = true := by decide +kernel

private theorem rates39 : Rates.check 78
    (multiplier 78).1 (multiplier 78).2 = true := by decide +kernel

private theorem rates40 : Rates.check 80
    (multiplier 80).1 (multiplier 80).2 = true := by decide +kernel

private theorem rates41 : Rates.check 82
    (multiplier 82).1 (multiplier 82).2 = true := by decide +kernel

private theorem rates42 : Rates.check 84
    (multiplier 84).1 (multiplier 84).2 = true := by decide +kernel

private theorem rates43 : Rates.check 86
    (multiplier 86).1 (multiplier 86).2 = true := by decide +kernel

private theorem rates44 : Rates.check 88
    (multiplier 88).1 (multiplier 88).2 = true := by decide +kernel

private theorem rates45 : Rates.check 90
    (multiplier 90).1 (multiplier 90).2 = true := by decide +kernel

private theorem rates46 : Rates.check 92
    (multiplier 92).1 (multiplier 92).2 = true := by decide +kernel

private theorem rates47 : Rates.check 94
    (multiplier 94).1 (multiplier 94).2 = true := by decide +kernel

private theorem rates48 : Rates.check 96
    (multiplier 96).1 (multiplier 96).2 = true := by decide +kernel

private theorem rates49 : Rates.check 98
    (multiplier 98).1 (multiplier 98).2 = true := by decide +kernel

private theorem rates50 : Rates.check 100
    (multiplier 100).1 (multiplier 100).2 = true := by decide +kernel

private theorem rates51 : Rates.check 102
    (multiplier 102).1 (multiplier 102).2 = true := by decide +kernel

private theorem rates52 : Rates.check 104
    (multiplier 104).1 (multiplier 104).2 = true := by decide +kernel

private theorem rates53 : Rates.check 106
    (multiplier 106).1 (multiplier 106).2 = true := by decide +kernel

private theorem rates54 : Rates.check 108
    (multiplier 108).1 (multiplier 108).2 = true := by decide +kernel

private theorem rates55 : Rates.check 110
    (multiplier 110).1 (multiplier 110).2 = true := by decide +kernel

private theorem rates56 : Rates.check 112
    (multiplier 112).1 (multiplier 112).2 = true := by decide +kernel

private theorem rates57 : Rates.check 114
    (multiplier 114).1 (multiplier 114).2 = true := by decide +kernel

private theorem rates58 : Rates.check 116
    (multiplier 116).1 (multiplier 116).2 = true := by decide +kernel

private theorem rates59 : Rates.check 118
    (multiplier 118).1 (multiplier 118).2 = true := by decide +kernel

private theorem rates60 : Rates.check 120
    (multiplier 120).1 (multiplier 120).2 = true := by decide +kernel

private theorem rates61 : Rates.check 122
    (multiplier 122).1 (multiplier 122).2 = true := by decide +kernel

private theorem rates62 : Rates.check 124
    (multiplier 124).1 (multiplier 124).2 = true := by decide +kernel

private theorem rates63 : Rates.check 126
    (multiplier 126).1 (multiplier 126).2 = true := by decide +kernel

theorem rates {m : ℕ} [NeZero m] (hl : 17 ≤ m) (hu : m ≤ 63) :
    Rates (2*m) (multiplier (2*m)).1 (multiplier (2*m)).2 := by
  apply Rates.sound
  by_cases h17 : m = 17
  · subst m
    exact rates17
  by_cases h18 : m = 18
  · subst m
    exact rates18
  by_cases h19 : m = 19
  · subst m
    exact rates19
  by_cases h20 : m = 20
  · subst m
    exact rates20
  by_cases h21 : m = 21
  · subst m
    exact rates21
  by_cases h22 : m = 22
  · subst m
    exact rates22
  by_cases h23 : m = 23
  · subst m
    exact rates23
  by_cases h24 : m = 24
  · subst m
    exact rates24
  by_cases h25 : m = 25
  · subst m
    exact rates25
  by_cases h26 : m = 26
  · subst m
    exact rates26
  by_cases h27 : m = 27
  · subst m
    exact rates27
  by_cases h28 : m = 28
  · subst m
    exact rates28
  by_cases h29 : m = 29
  · subst m
    exact rates29
  by_cases h30 : m = 30
  · subst m
    exact rates30
  by_cases h31 : m = 31
  · subst m
    exact rates31
  by_cases h32 : m = 32
  · subst m
    exact rates32
  by_cases h33 : m = 33
  · subst m
    exact rates33
  by_cases h34 : m = 34
  · subst m
    exact rates34
  by_cases h35 : m = 35
  · subst m
    exact rates35
  by_cases h36 : m = 36
  · subst m
    exact rates36
  by_cases h37 : m = 37
  · subst m
    exact rates37
  by_cases h38 : m = 38
  · subst m
    exact rates38
  by_cases h39 : m = 39
  · subst m
    exact rates39
  by_cases h40 : m = 40
  · subst m
    exact rates40
  by_cases h41 : m = 41
  · subst m
    exact rates41
  by_cases h42 : m = 42
  · subst m
    exact rates42
  by_cases h43 : m = 43
  · subst m
    exact rates43
  by_cases h44 : m = 44
  · subst m
    exact rates44
  by_cases h45 : m = 45
  · subst m
    exact rates45
  by_cases h46 : m = 46
  · subst m
    exact rates46
  by_cases h47 : m = 47
  · subst m
    exact rates47
  by_cases h48 : m = 48
  · subst m
    exact rates48
  by_cases h49 : m = 49
  · subst m
    exact rates49
  by_cases h50 : m = 50
  · subst m
    exact rates50
  by_cases h51 : m = 51
  · subst m
    exact rates51
  by_cases h52 : m = 52
  · subst m
    exact rates52
  by_cases h53 : m = 53
  · subst m
    exact rates53
  by_cases h54 : m = 54
  · subst m
    exact rates54
  by_cases h55 : m = 55
  · subst m
    exact rates55
  by_cases h56 : m = 56
  · subst m
    exact rates56
  by_cases h57 : m = 57
  · subst m
    exact rates57
  by_cases h58 : m = 58
  · subst m
    exact rates58
  by_cases h59 : m = 59
  · subst m
    exact rates59
  by_cases h60 : m = 60
  · subst m
    exact rates60
  by_cases h61 : m = 61
  · subst m
    exact rates61
  by_cases h62 : m = 62
  · subst m
    exact rates62
  by_cases h63 : m = 63
  · subst m
    exact rates63
  omega

end Erdos1045.Filters
