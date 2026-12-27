module

public import Diameter.Defs
public import Diameter.BoxSamplesMedium
public import Diameter.BoxSamplesA
public import Diameter.BoxSamplesB
public import Diameter.BoxSamplesC
public import Diameter.BoxSamplesD
public import Diameter.BoxSamplesE
public import Diameter.BoxSamplesF
public import Diameter.BoxSamplesG
public import Diameter.BoxSamplesH
public import Diameter.BoxSamplesI
import Diameter.BuildAfterIntervalCircles

@[expose] public section

namespace Erdos1045.Box

open Filters

/-- Enclosures for the first Fourier coefficient and the score of each
representative in the finite crossing lists. -/
theorem sample_pv_high {m : ℕ} [NeZero m] (hl : 17 ≤ m) (hu : m ≤ 63)
    {a : Sample} (ha : a ∈ samples m) : a.PV m := by
  by_cases h17 : m = 17
  · subst m
    exact Cert.pv17 a ha
  by_cases h18 : m = 18
  · subst m
    exact Cert.pv18 a ha
  by_cases h19 : m = 19
  · subst m
    exact Cert.pv19 a ha
  by_cases h20 : m = 20
  · subst m
    exact Cert.pv20 a ha
  by_cases h21 : m = 21
  · subst m
    exact Cert.pv21 a ha
  by_cases h22 : m = 22
  · subst m
    exact Cert.pv22 a ha
  by_cases h23 : m = 23
  · subst m
    exact Cert.pv23 a ha
  by_cases h24 : m = 24
  · subst m
    exact Cert.pv24 a ha
  by_cases h25 : m = 25
  · subst m
    exact Cert.pv25 a ha
  by_cases h26 : m = 26
  · subst m
    exact Cert.pv26 a ha
  by_cases h27 : m = 27
  · subst m
    exact Cert.pv27 a ha
  by_cases h28 : m = 28
  · subst m
    exact Cert.pv28 a ha
  by_cases h29 : m = 29
  · subst m
    exact Cert.pv29 a ha
  by_cases h30 : m = 30
  · subst m
    exact Cert.pv30 a ha
  by_cases h31 : m = 31
  · subst m
    exact Cert.pv31 a ha
  by_cases h32 : m = 32
  · subst m
    exact Cert.pv32 a ha
  by_cases h33 : m = 33
  · subst m
    exact Cert.pv33 a ha
  by_cases h34 : m = 34
  · subst m
    exact Cert.pv34 a ha
  by_cases h35 : m = 35
  · subst m
    exact Cert.pv35 a ha
  by_cases h36 : m = 36
  · subst m
    exact Cert.pv36 a ha
  by_cases h37 : m = 37
  · subst m
    exact Cert.pv37 a ha
  by_cases h38 : m = 38
  · subst m
    exact Cert.pv38 a ha
  by_cases h39 : m = 39
  · subst m
    exact Cert.pv39 a ha
  by_cases h40 : m = 40
  · subst m
    exact Cert.pv40 a ha
  by_cases h41 : m = 41
  · subst m
    exact Cert.pv41 a ha
  by_cases h42 : m = 42
  · subst m
    exact Cert.pv42 a ha
  by_cases h43 : m = 43
  · subst m
    exact Cert.pv43 a ha
  by_cases h44 : m = 44
  · subst m
    exact Cert.pv44 a ha
  by_cases h45 : m = 45
  · subst m
    exact Cert.pv45 a ha
  by_cases h46 : m = 46
  · subst m
    exact Cert.pv46 a ha
  by_cases h47 : m = 47
  · subst m
    exact Cert.pv47 a ha
  by_cases h48 : m = 48
  · subst m
    exact Cert.pv48 a ha
  by_cases h49 : m = 49
  · subst m
    exact Cert.pv49 a ha
  by_cases h50 : m = 50
  · subst m
    exact Cert.pv50 a ha
  by_cases h51 : m = 51
  · subst m
    exact Cert.pv51 a ha
  by_cases h52 : m = 52
  · subst m
    exact Cert.pv52 a ha
  by_cases h53 : m = 53
  · subst m
    exact Cert.pv53 a ha
  by_cases h54 : m = 54
  · subst m
    exact Cert.pv54 a ha
  by_cases h55 : m = 55
  · subst m
    exact Cert.pv55 a ha
  by_cases h56 : m = 56
  · subst m
    exact Cert.pv56 a ha
  by_cases h57 : m = 57
  · subst m
    exact Cert.pv57 a ha
  by_cases h58 : m = 58
  · subst m
    exact Cert.pv58 a ha
  by_cases h59 : m = 59
  · subst m
    exact Cert.pv59 a ha
  by_cases h60 : m = 60
  · subst m
    exact Cert.pv60 a ha
  by_cases h61 : m = 61
  · subst m
    exact Cert.pv61 a ha
  by_cases h62 : m = 62
  · subst m
    exact Cert.pv62 a ha
  by_cases h63 : m = 63
  · subst m
    exact Cert.pv63 a ha
  omega

end Erdos1045.Box
