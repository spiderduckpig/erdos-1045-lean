module

public import Diameter.WordAssembly

/-!
# Joining the individual global comparisons at orders 48 through 126

Each comparison specifies a stationary root and proves the complete
description of its maximizers. The join uses each even order once.
-/

@[expose] public section

namespace Erdos1045.Word

structure Orders48_126 : Prop where
  n48 : Secant.Classified 24
  n50 : Secant.Classified 25
  n52 : Secant.Classified 26
  n54 : Secant.Classified 27
  n56 : Secant.Classified 28
  n58 : Secant.Classified 29
  n60 : Secant.Classified 30
  n62 : Secant.Classified 31
  n64 : Secant.Classified 32
  n66 : Secant.Classified 33
  n68 : Secant.Classified 34
  n70 : Secant.Classified 35
  n72 : Secant.Classified 36
  n74 : Secant.Classified 37
  n76 : Secant.Classified 38
  n78 : Secant.Classified 39
  n80 : Secant.Classified 40
  n82 : Secant.Classified 41
  n84 : Secant.Classified 42
  n86 : Secant.Classified 43
  n88 : Secant.Classified 44
  n90 : Secant.Classified 45
  n92 : Secant.Classified 46
  n94 : Secant.Classified 47
  n96 : Secant.Classified 48
  n98 : Secant.Classified 49
  n100 : Secant.Classified 50
  n102 : Secant.Classified 51
  n104 : Secant.Classified 52
  n106 : Secant.Classified 53
  n108 : Secant.Classified 54
  n110 : Secant.Classified 55
  n112 : Secant.Classified 56
  n114 : Secant.Classified 57
  n116 : Secant.Classified 58
  n118 : Secant.Classified 59
  n120 : Secant.Classified 60
  n122 : Secant.Classified 61
  n124 : Secant.Classified 62
  n126 : Secant.Classified 63

theorem Orders48_126.through (h : Orders48_126) (h46 : Secant.Through 23) :
    Secant.Through 63 := by
  have h48 := Secant.Through.next_order (k := 23) h46 h.n48
  have h50 := Secant.Through.next_order (k := 24) h48 h.n50
  have h52 := Secant.Through.next_order (k := 25) h50 h.n52
  have h54 := Secant.Through.next_order (k := 26) h52 h.n54
  have h56 := Secant.Through.next_order (k := 27) h54 h.n56
  have h58 := Secant.Through.next_order (k := 28) h56 h.n58
  have h60 := Secant.Through.next_order (k := 29) h58 h.n60
  have h62 := Secant.Through.next_order (k := 30) h60 h.n62
  have h64 := Secant.Through.next_order (k := 31) h62 h.n64
  have h66 := Secant.Through.next_order (k := 32) h64 h.n66
  have h68 := Secant.Through.next_order (k := 33) h66 h.n68
  have h70 := Secant.Through.next_order (k := 34) h68 h.n70
  have h72 := Secant.Through.next_order (k := 35) h70 h.n72
  have h74 := Secant.Through.next_order (k := 36) h72 h.n74
  have h76 := Secant.Through.next_order (k := 37) h74 h.n76
  have h78 := Secant.Through.next_order (k := 38) h76 h.n78
  have h80 := Secant.Through.next_order (k := 39) h78 h.n80
  have h82 := Secant.Through.next_order (k := 40) h80 h.n82
  have h84 := Secant.Through.next_order (k := 41) h82 h.n84
  have h86 := Secant.Through.next_order (k := 42) h84 h.n86
  have h88 := Secant.Through.next_order (k := 43) h86 h.n88
  have h90 := Secant.Through.next_order (k := 44) h88 h.n90
  have h92 := Secant.Through.next_order (k := 45) h90 h.n92
  have h94 := Secant.Through.next_order (k := 46) h92 h.n94
  have h96 := Secant.Through.next_order (k := 47) h94 h.n96
  have h98 := Secant.Through.next_order (k := 48) h96 h.n98
  have h100 := Secant.Through.next_order (k := 49) h98 h.n100
  have h102 := Secant.Through.next_order (k := 50) h100 h.n102
  have h104 := Secant.Through.next_order (k := 51) h102 h.n104
  have h106 := Secant.Through.next_order (k := 52) h104 h.n106
  have h108 := Secant.Through.next_order (k := 53) h106 h.n108
  have h110 := Secant.Through.next_order (k := 54) h108 h.n110
  have h112 := Secant.Through.next_order (k := 55) h110 h.n112
  have h114 := Secant.Through.next_order (k := 56) h112 h.n114
  have h116 := Secant.Through.next_order (k := 57) h114 h.n116
  have h118 := Secant.Through.next_order (k := 58) h116 h.n118
  have h120 := Secant.Through.next_order (k := 59) h118 h.n120
  have h122 := Secant.Through.next_order (k := 60) h120 h.n122
  have h124 := Secant.Through.next_order (k := 61) h122 h.n124
  have h126 := Secant.Through.next_order (k := 62) h124 h.n126
  exact h126

theorem Roots16_32.assemble_direct (lo : Roots16_32) (mid : Secant.Through 23)
    (hi : Orders48_126) : EvenClassification :=
  lo.assemble (hi.through mid)

end Erdos1045.Word
