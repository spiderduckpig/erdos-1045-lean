module

public import Diameter.ConeCapCell
import Diameter.BuildGroup0301

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.Caps

private theorem rough3cell0 : Cell 3 3 12.25 0.87 0.8 0.44 0 0.005859375 0.57735 0.57736 0.790204 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem rough3cell1 : Cell 3 3 12.25 0.87 0.8 0.44 0.005859375 0.01171875 0.57735 0.57736 0.787541 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem rough3cell2 : Cell 3 3 12.25 0.87 0.8 0.44 0.01171875 0.017578125 0.57735 0.57736 0.784846 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem rough3cell3 : Cell 3 3 12.25 0.87 0.8 0.44 0.017578125 0.0205078125 0.57735 0.57736 0.779814 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem rough3cell4 : Cell 3 3 12.25 0.87 0.8 0.44 0.0205078125 0.0234375 0.57735 0.57736 0.778444 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

theorem rough3 : Covered 3 3 12.25 0.87 0.8 0.44 0 0.0234375 :=
  Covered.join (Covered.join (Covered.join (Covered.join (rough3cell0.covers)
    rough3cell1.covers)
    rough3cell2.covers)
    rough3cell3.covers)
    rough3cell4.covers

private theorem rough4cell0 : Cell 4 4 12.25 0.87 0.55 0.44 0 0.015625 0.5 0.5 0.569602 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem rough4cell1 : Cell 4 4 12.25 0.87 0.55 0.44 0.015625 0.03125 0.5 0.5 0.572688 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

theorem rough4 : Covered 4 4 12.25 0.87 0.55 0.44 0 0.03125 :=
  Covered.join (rough4cell0.covers)
    rough4cell1.covers

private theorem rough5cell0 : Cell 5 5 12.25 0.87 0.46 0.44 0 0.0390625 0.44721 0.44722 0.527563 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

theorem rough5 : Covered 5 5 12.25 0.87 0.46 0.44 0 0.0390625 :=
  rough5cell0.covers

private theorem rough6cell0 : Cell 6 6 12.25 0.87 0.4 0.44 0 0.0234375 0.40824 0.40825 0.445816 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem rough6cell1 : Cell 6 6 12.25 0.87 0.4 0.44 0.0234375 0.046875 0.40824 0.40825 0.464466 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

theorem rough6 : Covered 6 6 12.25 0.87 0.4 0.44 0 0.046875 :=
  Covered.join (rough6cell0.covers)
    rough6cell1.covers

private theorem rough7cell0 : Cell 7 7 12.25 0.87 0.375 0.44 0 0.0546875 0.37796 0.37797 0.493128 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

theorem rough7 : Covered 7 7 12.25 0.87 0.375 0.44 0 0.0546875 :=
  rough7cell0.covers

private theorem rough8cell0 : Cell 8 8 12.25 0.87 0.35 0.44 0 0.0625 0.35355 0.35356 0.493045 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

theorem rough8 : Covered 8 8 12.25 0.87 0.35 0.44 0 0.0625 :=
  rough8cell0.covers

private theorem rough9cell0 : Cell 9 12 12.25 0.87 0.33 0.44 0 0.046875 0.28867 0.33334 0.455264 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem rough9cell1 : Cell 9 12 12.25 0.87 0.33 0.44 0.046875 0.0703125 0.28867 0.33334 0.4523 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem rough9cell2 : Cell 9 12 12.25 0.87 0.33 0.44 0.0703125 0.09375 0.28867 0.33334 0.479971 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

theorem rough9 : Covered 9 12 12.25 0.87 0.33 0.44 0 0.09375 :=
  Covered.join (Covered.join (rough9cell0.covers)
    rough9cell1.covers)
    rough9cell2.covers

end Erdos1045.Cone.Caps
