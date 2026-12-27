module

public import Diameter.ConeCapCell
import Diameter.BuildAfterSmallWitness

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.Caps

private theorem fine2cell0 : Cell 2 2 3.8 0.4 0.41 0.245 0 0.015625 0.7071 0.70711 0.301104 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

theorem fine2 : Covered 2 2 3.8 0.4 0.41 0.245 0 0.015625 :=
  fine2cell0.covers

private theorem fine3cell0 : Cell 3 3 3.8 0.4 0.3 0.245 0 0.0234375 0.57735 0.57736 0.245462 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

theorem fine3 : Covered 3 3 3.8 0.4 0.3 0.245 0 0.0234375 :=
  fine3cell0.covers

private theorem fine4cell0 : Cell 4 4 3.8 0.4 0.26 0.245 0 0.03125 0.5 0.5 0.240046 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

theorem fine4 : Covered 4 4 3.8 0.4 0.26 0.245 0 0.03125 :=
  fine4cell0.covers

private theorem fine5cell0 : Cell 5 0 3.8 0.4 0.23 0.245 0 0.015625 0 0.44722 0.236183 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem fine5cell1 : Cell 5 0 3.8 0.4 0.23 0.245 0.015625 0.03125 0 0.44722 0.247998 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem fine5cell2 : Cell 5 0 3.8 0.4 0.23 0.245 0.03125 0.0390625 0 0.44722 0.24737 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem fine5cell3 : Cell 5 0 3.8 0.4 0.23 0.245 0.0390625 0.046875 0 0.44722 0.254248 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem fine5cell4 : Cell 5 0 3.8 0.4 0.23 0.245 0.046875 0.0625 0 0.40825 0.274546 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem fine5cell5 : Cell 5 0 3.8 0.4 0.23 0.245 0.0625 0.09375 0 0.35356 0.314986 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem fine5cell6 : Cell 5 0 3.8 0.4 0.23 0.245 0.09375 0.125 0 0.28868 0.343885 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem fine5cell7 : Cell 5 0 3.8 0.4 0.23 0.245 0.125 0.25 0 0.25 0.490618 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem fine5cell8 : Cell 5 0 3.8 0.4 0.23 0.245 0.25 0.375 0 0.17678 0.535963 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem fine5cell9 : Cell 5 0 3.8 0.4 0.23 0.245 0.375 0.5 0 0.14434 0.493663 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

theorem fine5 : Covered 5 0 3.8 0.4 0.23 0.245 0 0.5 :=
  Covered.join (Covered.join (Covered.join (Covered.join (Covered.join (Covered.join (Covered.join (Covered.join (Covered.join (fine5cell0.covers)
    fine5cell1.covers)
    fine5cell2.covers)
    fine5cell3.covers)
    fine5cell4.covers)
    fine5cell5.covers)
    fine5cell6.covers)
    fine5cell7.covers)
    fine5cell8.covers)
    fine5cell9.covers

private theorem cut2cell0 : Cell 2 0 2 0.2 0.27 0.177 0 0.015625 0 0.70711 0.188927 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem cut2cell1 : Cell 2 0 2 0.2 0.27 0.177 0.015625 0.0234375 0 0.70711 0.187107 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem cut2cell2 : Cell 2 0 2 0.2 0.27 0.177 0.0234375 0.03125 0 0.57736 0.18928 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem cut2cell3 : Cell 2 0 2 0.2 0.27 0.177 0.03125 0.0625 0 0.5 0.217566 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem cut2cell4 : Cell 2 0 2 0.2 0.27 0.177 0.0625 0.125 0 0.35356 0.265887 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem cut2cell5 : Cell 2 0 2 0.2 0.27 0.177 0.125 0.25 0 0.25 0.348936 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

private theorem cut2cell6 : Cell 2 0 2 0.2 0.27 0.177 0.25 0.5 0 0.17678 0.38359 := by
  norm_num [Cell, varHi, maxHi, productLo, cosLo, height, wLo, wLo₂, capE, sinLo, max_def, min_def]

theorem cut2 : Covered 2 0 2 0.2 0.27 0.177 0 0.5 :=
  Covered.join (Covered.join (Covered.join (Covered.join (Covered.join (Covered.join (cut2cell0.covers)
    cut2cell1.covers)
    cut2cell2.covers)
    cut2cell3.covers)
    cut2cell4.covers)
    cut2cell5.covers)
    cut2cell6.covers

end Erdos1045.Cone.Caps
