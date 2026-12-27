module

public import Diameter.GraphMatch
public import Diameter.GraphWordTable
public import Diameter.SmallShort

/-!
# Matched block lists at orders twelve and fourteen
-/

@[expose] public section

namespace Erdos1045.Sine

namespace CycleMatch

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem filter12 : words12.all (fun c => !test c || decide (c ∈ short12)) = true := by
  decide +kernel

theorem filter14 : words14.all (fun c => !test c || decide (c ∈ short14)) = true := by
  decide +kernel

theorem survives {L A : List (List ℕ)} {c : List ℕ}
    (ha : L.all (fun v => !test v || decide (v ∈ A)) = true) (h : c ∈ L)
    (ht : test c = true) : c ∈ A := by
  simpa only [ht,Bool.not_true,Bool.false_or,decide_eq_true_eq] using List.all_eq_true.mp ha c h

end CycleMatch

namespace Chart

theorem matched12 {z : Fin 12 → ℂ} (p : Chart z) (h : List.ofFn p.c ∈ words 12)
    (hm : ∃ u, Cone.Perfect z u) : List.ofFn p.c ∈ short12 :=
  CycleMatch.survives CycleMatch.filter12 (words_12 ▸ h) (p.match_test hm)

theorem matched14 {z : Fin 14 → ℂ} (p : Chart z) (h : List.ofFn p.c ∈ words 14)
    (hm : ∃ u, Cone.Perfect z u) : List.ofFn p.c ∈ short14 :=
  CycleMatch.survives CycleMatch.filter14 (words_14 ▸ h) (p.match_test hm)

end Chart
end Erdos1045.Sine
