module

public import Diameter.FiltersCost
import Diameter.BuildAfterStationaryCenter102

@[expose] public section

namespace Erdos1045.Filters

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def reps17 : List ℕ := [
  1984, 992, 960, 3040, 1952, 1504, 480, 3552, 976, 1888, 3808, 1760, 1520, 1936,
  1472, 2528, 928, 1904, 1776, 2544, 896, 3856, 1728, 3024, 3824, 944, 2976, 752,
  3888, 736, 3920, 448, 3010]

def prices17 : List Price := [
  ⟨true, 4882⟩, ⟨false, 3164⟩, ⟨false, 6292⟩, ⟨false, 7140⟩, ⟨false, 6650⟩,
  ⟨false, 5295⟩, ⟨false, 3386⟩, ⟨false, 1163⟩, ⟨true, 1163⟩, ⟨true, 3386⟩,
  ⟨true, 5295⟩, ⟨true, 6650⟩, ⟨true, 7140⟩, ⟨true, 6292⟩, ⟨true, 3164⟩,
  ⟨false, 4882⟩]

theorem check17 :
    (nonminimal 17 ||| support reps17 |||
      expensive 17 20 246055 (fees 17 prices17)) = allMask 17 := by
  decide +kernel

theorem cover17 {keep : ℕ → Prop} (hk : Invariant 17 keep)
    (bound : ∀ x < 2 ^ 17, keep x → cost (fees 17 prices17) x ≤ 246055)
    (x : ℕ) (hx : x < 2 ^ 17) (hkeep : keep x) : Covered 17 reps17 x :=
  cover_of_cost (by decide) (by decide) check17 hk bound x hx hkeep

def reps18 : List ℕ := [
  4032, 1984, 992, 4000, 1920, 3040, 3008, 960, 1952, 3936]

def prices18 : List Price := [
  ⟨true, 5678⟩, ⟨false, 2613⟩, ⟨false, 6000⟩, ⟨false, 7125⟩, ⟨false, 6920⟩,
  ⟨false, 5847⟩, ⟨false, 4196⟩, ⟨false, 2185⟩, ⟨false, 0⟩, ⟨true, 2185⟩,
  ⟨true, 4196⟩, ⟨true, 5847⟩, ⟨true, 6920⟩, ⟨true, 7125⟩, ⟨true, 6000⟩,
  ⟨true, 2613⟩, ⟨false, 5678⟩]

theorem check18 :
    (nonminimal 18 ||| support reps18 |||
      expensive 18 20 246922 (fees 18 prices18)) = allMask 18 := by
  decide +kernel

theorem cover18 {keep : ℕ → Prop} (hk : Invariant 18 keep)
    (bound : ∀ x < 2 ^ 18, keep x → cost (fees 18 prices18) x ≤ 246922)
    (x : ℕ) (hx : x < 2 ^ 18) (hkeep : keep x) : Covered 18 reps18 x :=
  cover_of_cost (by decide) (by decide) check18 hk bound x hx hkeep

def reps19 : List ℕ := [
  4032, 3968, 1984, 6080, 4000, 6112]

def prices19 : List Price := [
  ⟨true, 6447⟩, ⟨false, 2063⟩, ⟨false, 5682⟩, ⟨false, 7053⟩, ⟨false, 7103⟩,
  ⟨false, 6286⟩, ⟨false, 4876⟩, ⟨false, 3075⟩, ⟨false, 1050⟩, ⟨true, 1050⟩,
  ⟨true, 3075⟩, ⟨true, 4876⟩, ⟨true, 6286⟩, ⟨true, 7103⟩, ⟨true, 7053⟩,
  ⟨true, 5682⟩, ⟨true, 2063⟩, ⟨false, 6447⟩]

theorem check19 :
    (nonminimal 19 ||| support reps19 |||
      expensive 19 20 268937 (fees 19 prices19)) = allMask 19 := by
  decide +kernel

theorem cover19 {keep : ℕ → Prop} (hk : Invariant 19 keep)
    (bound : ∀ x < 2 ^ 19, keep x → cost (fees 19 prices19) x ≤ 268937)
    (x : ℕ) (hx : x < 2 ^ 19) (hkeep : keep x) : Covered 19 reps19 x :=
  cover_of_cost (by decide) (by decide) check19 hk bound x hx hkeep

def reps20 : List ℕ := [
  8064, 4032, 3968, 12224, 8000, 1984, 6080]

def prices20 : List Price := [
  ⟨true, 7190⟩, ⟨false, 1518⟩, ⟨false, 5343⟩, ⟨false, 6934⟩, ⟨false, 7214⟩,
  ⟨false, 6628⟩, ⟨false, 5443⟩, ⟨false, 3845⟩, ⟨false, 1986⟩, ⟨false, 0⟩,
  ⟨true, 1986⟩, ⟨true, 3845⟩, ⟨true, 5443⟩, ⟨true, 6628⟩, ⟨true, 7214⟩,
  ⟨true, 6934⟩, ⟨true, 5343⟩, ⟨true, 1518⟩, ⟨false, 7190⟩]

theorem check20 :
    (nonminimal 20 ||| support reps20 |||
      expensive 20 20 289518 (fees 20 prices20)) = allMask 20 := by
  decide +kernel

theorem cover20 {keep : ℕ → Prop} (hk : Invariant 20 keep)
    (bound : ∀ x < 2 ^ 20, keep x → cost (fees 20 prices20) x ≤ 289518)
    (x : ℕ) (hx : x < 2 ^ 20) (hkeep : keep x) : Covered 20 reps20 x :=
  cover_of_cost (by decide) (by decide) check20 hk bound x hx hkeep

end Erdos1045.Filters
