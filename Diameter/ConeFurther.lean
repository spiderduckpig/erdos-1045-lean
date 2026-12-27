module

public import Diameter.ConeSelection
public import Diameter.FiltersDecisionA
public import Diameter.FiltersDecisionB
public import Diameter.FiltersReverseA
public import Diameter.FiltersReverseB
public import Diameter.BoxSamplesA
public import Diameter.BoxSamplesB
public import Diameter.IntervalScoresA
public import Diameter.IntervalScoresB
public import Diameter.IntervalPotentialProofA
public import Diameter.IntervalPotentialProofB
public import Mathlib.Tactic.IntervalCases

/-!
# Selection from the grid estimates at orders 48 through 60
-/

@[expose] public section

namespace Erdos1045.Cone

open Filters Filters.Local

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem selection24 : Selection 24 :=
  Selection.of_tables (rs := reps24)
    (single_of_checks (by decide) gridCheck24 accurate24 limit24 (by decide +kernel) treeCheck24)
    filtered24 (by decide +kernel) GridModel.gap24 Box.Cert.pv24
    Potential.ready24 Potential.check24

theorem selection25 : Selection 25 :=
  Selection.of_tables (rs := reps25)
    (single_of_checks (by decide) gridCheck25 accurate25 limit25 (by decide +kernel) treeCheck25)
    filtered25 (by decide +kernel) GridModel.gap25 Box.Cert.pv25
    Potential.ready25 Potential.check25

theorem selection26 : Selection 26 :=
  Selection.of_tables (rs := reps26)
    (single_of_checks (by decide) gridCheck26 accurate26 limit26 (by decide +kernel) treeCheck26)
    filtered26 (by decide +kernel) GridModel.gap26 Box.Cert.pv26
    Potential.ready26 Potential.check26

theorem selection27 : Selection 27 :=
  Selection.of_tables (rs := reps27)
    (single_of_checks (by decide) gridCheck27 accurate27 limit27 (by decide +kernel) treeCheck27)
    filtered27 (by decide +kernel) GridModel.gap27 Box.Cert.pv27
    Potential.ready27 Potential.check27

theorem selection28 : Selection 28 :=
  Selection.of_tables (rs := reps28)
    (single_of_checks (by decide) gridCheck28 accurate28 limit28 (by decide +kernel) treeCheck28)
    filtered28 (by decide +kernel) GridModel.gap28 Box.Cert.pv28
    Potential.ready28 Potential.check28

theorem selection29 : Selection 29 :=
  Selection.of_tables (rs := reps29)
    (single_of_checks (by decide) gridCheck29 accurate29 limit29 (by decide +kernel) treeCheck29)
    filtered29 (by decide +kernel) GridModel.gap29 Box.Cert.pv29
    Potential.ready29 Potential.check29

theorem selection30 : Selection 30 :=
  Selection.of_tables (rs := reps30)
    (single_of_checks (by decide) gridCheck30 accurate30 limit30 (by decide +kernel) treeCheck30)
    filtered30 (by decide +kernel) GridModel.gap30 Box.Cert.pv30
    Potential.ready30 Potential.check30

theorem selection_further {m : ℕ} [NeZero m] (hl : 24 ≤ m) (hu : m ≤ 30) : Selection m := by
  interval_cases m
  · exact selection24
  · exact selection25
  · exact selection26
  · exact selection27
  · exact selection28
  · exact selection29
  · exact selection30

theorem best_further {m : ℕ} [NeZero m] (hl : 24 ≤ m) (hu : m ≤ 30)
    {s : Fin (2*m) → Bool} (hs : Word.Anti s) :
    Box.score s ≤ Box.score (Word.canonical m) :=
  best_of_single (selection_further hl hu).one hs

end Erdos1045.Cone

namespace Erdos1045.Word

theorem selects_further {m : ℕ} [NeZero m] (hl : 24 ≤ m) (hu : m ≤ 30)
    (hr : GridRegion m) : Selects m :=
  (Cone.selection_further hl hu).selects (by omega) (by omega) hr

end Erdos1045.Word
