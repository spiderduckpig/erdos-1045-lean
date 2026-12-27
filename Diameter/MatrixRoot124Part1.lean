module

public import Diameter.MatrixRoot124Input
import Diameter.BuildGroup0165

@[expose] public section

namespace Erdos1045.SecantMatrix.Root124

set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option Elab.async false

private theorem r123 : block 123 3 = true := by decide +kernel

private theorem r126 : block 126 3 = true := by decide +kernel

private theorem r129 : block 129 3 = true := by decide +kernel

private theorem r132 : block 132 3 = true := by decide +kernel

private theorem r135 : block 135 3 = true := by decide +kernel

private theorem r138 : block 138 3 = true := by decide +kernel

private theorem r141 : block 141 3 = true := by decide +kernel

private theorem r144 : block 144 3 = true := by decide +kernel

private theorem r147 : block 147 3 = true := by decide +kernel

private theorem r150 : block 150 3 = true := by decide +kernel

private theorem r153 : block 153 3 = true := by decide +kernel

private theorem r156 : block 156 2 = true := by decide +kernel

private theorem r158 : block 158 2 = true := by decide +kernel

private theorem r160 : block 160 2 = true := by decide +kernel

private theorem r162 : block 162 2 = true := by decide +kernel

private theorem r164 : block 164 2 = true := by decide +kernel

private theorem r166 : block 166 2 = true := by decide +kernel

private theorem r168 : block 168 2 = true := by decide +kernel

private theorem r170 : block 170 2 = true := by decide +kernel

private theorem r172 : block 172 2 = true := by decide +kernel

private theorem r174 : block 174 2 = true := by decide +kernel

private theorem r176 : block 176 2 = true := by decide +kernel

theorem part1 : block 123 55 = true := by
  have h6 : block 123 6 = true :=
    Fixed.scan_join (a := 123) (b := 3) (c := 3) r123 r126
  have h9 : block 123 9 = true :=
    Fixed.scan_join (a := 123) (b := 6) (c := 3) h6 r129
  have h12 : block 123 12 = true :=
    Fixed.scan_join (a := 123) (b := 9) (c := 3) h9 r132
  have h15 : block 123 15 = true :=
    Fixed.scan_join (a := 123) (b := 12) (c := 3) h12 r135
  have h18 : block 123 18 = true :=
    Fixed.scan_join (a := 123) (b := 15) (c := 3) h15 r138
  have h21 : block 123 21 = true :=
    Fixed.scan_join (a := 123) (b := 18) (c := 3) h18 r141
  have h24 : block 123 24 = true :=
    Fixed.scan_join (a := 123) (b := 21) (c := 3) h21 r144
  have h27 : block 123 27 = true :=
    Fixed.scan_join (a := 123) (b := 24) (c := 3) h24 r147
  have h30 : block 123 30 = true :=
    Fixed.scan_join (a := 123) (b := 27) (c := 3) h27 r150
  have h33 : block 123 33 = true :=
    Fixed.scan_join (a := 123) (b := 30) (c := 3) h30 r153
  have h35 : block 123 35 = true :=
    Fixed.scan_join (a := 123) (b := 33) (c := 2) h33 r156
  have h37 : block 123 37 = true :=
    Fixed.scan_join (a := 123) (b := 35) (c := 2) h35 r158
  have h39 : block 123 39 = true :=
    Fixed.scan_join (a := 123) (b := 37) (c := 2) h37 r160
  have h41 : block 123 41 = true :=
    Fixed.scan_join (a := 123) (b := 39) (c := 2) h39 r162
  have h43 : block 123 43 = true :=
    Fixed.scan_join (a := 123) (b := 41) (c := 2) h41 r164
  have h45 : block 123 45 = true :=
    Fixed.scan_join (a := 123) (b := 43) (c := 2) h43 r166
  have h47 : block 123 47 = true :=
    Fixed.scan_join (a := 123) (b := 45) (c := 2) h45 r168
  have h49 : block 123 49 = true :=
    Fixed.scan_join (a := 123) (b := 47) (c := 2) h47 r170
  have h51 : block 123 51 = true :=
    Fixed.scan_join (a := 123) (b := 49) (c := 2) h49 r172
  have h53 : block 123 53 = true :=
    Fixed.scan_join (a := 123) (b := 51) (c := 2) h51 r174
  have h55 : block 123 55 = true :=
    Fixed.scan_join (a := 123) (b := 53) (c := 2) h53 r176
  exact h55

end Erdos1045.SecantMatrix.Root124
