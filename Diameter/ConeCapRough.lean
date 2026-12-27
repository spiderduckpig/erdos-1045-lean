module

public import Diameter.ConeCapCell
import Diameter.BuildAfterFrozenZero

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.Caps

private theorem rough13cell0 : Cell 13 0 12.25 0.87 0.28 0.44 0 0.0625 0 0.27736 0.498265 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem rough13cell1 : Cell 13 0 12.25 0.87 0.28 0.44 0.0625 0.09375 0 0.27736 0.498108 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem rough13cell2 : Cell 13 0 12.25 0.87 0.28 0.44 0.09375 0.109375 0 0.27736 0.499966 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem rough13cell3 : Cell 13 0 12.25 0.87 0.28 0.44 0.109375 0.125 0 0.26727 0.518149 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem rough13cell4 : Cell 13 0 12.25 0.87 0.28 0.44 0.125 0.15625 0 0.25 0.568616 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem rough13cell5 : Cell 13 0 12.25 0.87 0.28 0.44 0.15625 0.1875 0 0.22361 0.602756 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem rough13cell6 : Cell 13 0 12.25 0.87 0.28 0.44 0.1875 0.25 0 0.20413 0.686327 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem rough13cell7 : Cell 13 0 12.25 0.87 0.28 0.44 0.25 0.3125 0 0.17678 0.728603 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem rough13cell8 : Cell 13 0 12.25 0.87 0.28 0.44 0.3125 0.375 0 0.15812 0.748382 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem rough13cell9 : Cell 13 0 12.25 0.87 0.28 0.44 0.375 0.5 0 0.14434 0.723646 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

theorem rough13 : Covered 13 0 12.25 0.87 0.28 0.44 0 0.5 :=
  Covered.join (Covered.join (Covered.join (Covered.join (Covered.join (Covered.join (Covered.join (Covered.join (Covered.join (rough13cell0.covers)
    rough13cell1.covers)
    rough13cell2.covers)
    rough13cell3.covers)
    rough13cell4.covers)
    rough13cell5.covers)
    rough13cell6.covers)
    rough13cell7.covers)
    rough13cell8.covers)
    rough13cell9.covers

end Erdos1045.Cone.Caps
